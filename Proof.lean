import Mathlib

namespace PM187

def len (n : ℕ) := 36*n^40
def small (n : ℕ) := n^10
def cut (n : ℕ) := n^3
def stop (n : ℕ) := (n+1)^4 + 256
def base (i : ℕ) := 2^(144*i^10)
def start (n : ℕ) := base (n^4)
def mult (i : ℕ) := Nat.factorial (i^4)
def mesh (i : ℕ) := 2^i
def depth (i : ℕ) := 16384*i^9
def wt (i : ℕ) := 2^(8192*i^9)
def period (i : ℕ) := mult i * base i

noncomputable def phase (i a : ℕ) : ℝ := (a:ℝ) / period i
noncomputable def coord (i a : ℕ) : ℝ := Int.fract ((a:ℝ) / base i) - 1/2
noncomputable def energy (I : Finset ℕ) (a : ℕ) : ℝ :=
  ∑ i ∈ I, (wt i:ℝ) * coord i a ^ 2

theorem len_pos {n : ℕ} (hn : 0 < n) : 0 < len n := by unfold len; positivity
theorem base_pos (i : ℕ) : 0 < base i := by unfold base; positivity
theorem mult_pos (i : ℕ) : 0 < mult i := Nat.factorial_pos _
theorem mesh_pos (i : ℕ) : 0 < mesh i := by unfold mesh; positivity
theorem period_pos (i : ℕ) : 0 < period i := Nat.mul_pos (mult_pos i) (base_pos i)
theorem wt_pos (i : ℕ) : 0 < wt i := by unfold wt; positivity

end PM187

/-! Bounds for centered circle coordinates of arithmetic progressions. -/

/-- Every displacement in a length-k window is bounded by k times the step. -/
theorem pm187Drift {k i j : ℕ} (hi : i < k) (hj : j < k) (w : ℝ) :
    |((i : ℝ) - (j : ℝ)) * w| ≤ (k : ℝ) * |w| := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hi' : (i : ℝ) < k := by exact_mod_cast hi
  have hj' : (j : ℝ) < k := by exact_mod_cast hj
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],
    by linarith [Nat.cast_nonneg (α := ℝ) j]⟩

/-- A congruence between numbers less than a unit apart is an equality. -/
theorem pm187CloseLift {a : ℝ} (z : ℤ) (hz : a = z) (ha : |a| < 1) : z = 0 := by
  rw [hz] at ha
  have hl : -1 < z := by exact_mod_cast (abs_lt.mp ha).1
  have hu : z < 1 := by exact_mod_cast (abs_lt.mp ha).2
  omega

/-- If the lift winds once, the squared norm changes by at most twice the
overshoot of the cut. The estimate also includes the cut itself. -/
theorem pm187OneWrap {x y B : ℝ} {z : ℤ} (hB : 0 ≤ B) (hsmall : B < 1/4)
    (hx : |x| ≤ 1/2 + B) (hy : -1/2 ≤ y ∧ y < 1/2) (hz : x - y = z) :
    |x^2 - y^2| ≤ 2*B := by
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  have hzlo : (-2 : ℝ) < z := by linarith
  have hzhi : (z : ℝ) < 2 := by linarith
  have hlo : -2 < z := by exact_mod_cast hzlo
  have hhi : z < 2 := by exact_mod_cast hzhi
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl
  · norm_num at hz
    have h : y = x + 1 := by linarith
    rw [h, show x^2 - (x+1)^2 = -2*x-1 by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · norm_num at hz
    rw [sub_eq_zero.mp hz, sub_self, abs_zero]
    positivity
  · norm_num at hz
    have h : y = x - 1 := by linarith
    rw [h, show x^2 - (x-1)^2 = 2*x-1 by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a repeated narrow cell the squared centered representatives follow
a single real quadratic up to the stated uniform cut error. -/
theorem pm187Cut {k h j₀ : ℕ} {τ T : ℝ} {y : ℕ → ℝ} {w : ℝ}
    (hh : 1 ≤ h) (hj₀ : j₀ + h < k)
    (hτ : 0 < τ) (hT : 0 < T) (hkT : 2*(k : ℝ) < T)
    (hw : (k : ℝ) * |w| < 1/4)
    (hy : ∀ j < k, -1/2 ≤ y j ∧ y j < 1/2)
    (hint : ∀ j < k, ∃ z : ℤ, y 0 + (j : ℝ)*w - y j = z)
    (hrep : |y (j₀+h) - y j₀| ≤ τ + (1/2 - |y j₀|)/T)
    (hnarrow : τ + (1/2 - |y j₀|)/T < 1/4) :
    ∀ j < k, |(y 0 + (j : ℝ)*w)^2 - (y j)^2| ≤ 4*(k : ℝ)*τ := by
  have hk : 0 < k := by omega
  have hj₀' : j₀ < k := by omega
  have hy₀ := hy 0 hk
  obtain ⟨z₀, hz₀⟩ := hint j₀ hj₀'
  by_cases hnear : 1/2 - |y j₀| ≤ (k : ℝ) * |w|
  · -- The equal-cell pair is too close to wrap. It measures the actual drift.
    obtain ⟨z₁, hz₁⟩ := hint (j₀+h) hj₀
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hhk : (h : ℝ) ≤ k := by exact_mod_cast (show h ≤ k by omega)
    have hhsmall : |(h : ℝ) * w| < 1/4 := by
      rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right hhk (abs_nonneg w)).trans_lt hw
    have hint' : (h : ℝ) * w - (y (j₀+h) - y j₀) = ((z₁-z₀ : ℤ) : ℝ) := by
      push_cast at hz₁ ⊢
      linarith
    have hz : z₁ - z₀ = 0 := by
      apply pm187CloseLift _ hint'
      have hdiff := abs_sub ((h : ℝ) * w) (y (j₀+h) - y j₀)
      linarith
    rw [hz, Int.cast_zero] at hint'
    rw [← sub_eq_zero.mp hint', abs_mul, Nat.abs_cast] at hrep
    have hs : (1/2 - |y j₀|)/T ≤ |w|/2 := by
      apply (div_le_iff₀ hT).mpr
      nlinarith [mul_le_mul_of_nonneg_right hkT.le (abs_nonneg w)]
    have hwt : |w| ≤ 2*τ := by
      nlinarith [mul_le_mul_of_nonneg_right hh' (abs_nonneg w)]
    intro j hj
    obtain ⟨z, hz⟩ := hint j hj
    have hd := pm187Drift hj hk w
    simp only [Nat.cast_zero, sub_zero] at hd
    have hbound : |y 0 + (j : ℝ)*w| ≤ 1/2 + (k : ℝ)*|w| :=
      (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith, hy₀.2.le⟩) hd)
    refine (pm187OneWrap (by positivity) hw hbound (hy j hj) hz).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hwt (Nat.cast_nonneg (α := ℝ) k)]
  · -- Far from the cut, all the integer corrections equal the one at index zero.
    have hfar (j : ℕ) (hj : j < k) :
        y j = y j₀ + ((j : ℝ) - j₀) * w := by
      obtain ⟨z, hz⟩ := hint j hj
      have hint' : y j₀ + ((j : ℝ) - j₀) * w - y j = ((z-z₀ : ℤ) : ℝ) := by
        push_cast
        linarith
      have hz' : z-z₀ = 0 := by
        apply pm187CloseLift _ hint'
        refine lt_of_le_of_lt (abs_sub _ _) ?_
        have hcenter : |y j| ≤ 1/2 := abs_le.mpr ⟨by linarith [(hy j hj).1], (hy j hj).2.le⟩
        have hu := abs_add_le (y j₀) (((j : ℝ) - j₀)*w)
        linarith [pm187Drift hj hj₀' w]
      rw [hz', Int.cast_zero] at hint'
      exact (sub_eq_zero.mp hint').symm
    intro j hj
    have hzero := hfar 0 hk
    norm_num at hzero
    have heq : y 0 + (j : ℝ)*w = y j := by linarith [hfar j hj]
    rw [heq, sub_self, abs_zero]
    positivity

/-- A close return of x at a gap dividing the dilation L produces a small
real step of the y orbit. The two orbit hypotheses are congruences modulo 1. -/
theorem pm187SmallStep {k h j₀ L : ℕ} {T a d c : ℝ} {x y : ℕ → ℝ}
    (hh : 1 ≤ h) (hj₀ : j₀+h < k) (hL : 0 < L) (hdvd : h ∣ L) (hT : 0 < T)
    (hx : ∀ j < k, ∃ z : ℤ, a + (j : ℝ)*d - x j = z)
    (hy : ∀ j < k, ∃ z : ℤ, (L : ℝ)*x j + c - y j = z)
    (hrep : |x (j₀+h) - x j₀| ≤ 1 / ((L : ℝ)*T)) :
    ∃ w : ℝ, |w| ≤ 1 / ((h : ℝ)*T) ∧
      ∀ j < k, ∃ z : ℤ, y 0 + (j : ℝ)*w - y j = z := by
  obtain ⟨q, rfl⟩ := hdvd
  let v := x (j₀+h) - x j₀
  obtain ⟨z₀, hz₀⟩ := hx j₀ (by omega)
  obtain ⟨z₁, hz₁⟩ := hx (j₀+h) hj₀
  have hv : v = (h : ℝ)*d - ((z₁ - z₀ : ℤ) : ℝ) := by
    dsimp [v]
    push_cast at hz₁ ⊢
    linarith
  refine ⟨(q : ℝ)*v, ?_, ?_⟩
  · have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have hL' : (0 : ℝ) < ↑(h*q) := by exact_mod_cast hL
    have hmul : |v| * (↑(h*q) * T) ≤ 1 :=
      (le_div_iff₀ (mul_pos hL' hT)).mp hrep
    rw [abs_mul, Nat.abs_cast, le_div_iff₀ (mul_pos hh' hT)]
    push_cast at hmul
    convert hmul using 1
    ring
  · intro j hj
    have hk : 0 < k := by omega
    obtain ⟨u, hu⟩ := hx 0 hk
    obtain ⟨u', hu'⟩ := hx j hj
    obtain ⟨r, hr⟩ := hy 0 hk
    obtain ⟨r', hr'⟩ := hy j hj
    refine ⟨(h : ℤ)*q*(u'-u) - (j : ℤ)*q*(z₁-z₀) + (r'-r), ?_⟩
    rw [hv]
    push_cast at hu hu' hr hr' ⊢
    linear_combination -(h : ℝ)*q*hu + (h : ℝ)*q*hu' - hr + hr'

/-- Turn the small-step estimate into the drift inequality used by the cut lemma. -/
theorem pm187ShortDrift {k h : ℕ} {T w : ℝ} (hh : 1 ≤ h) (hkT : 4*(k:ℝ) < T)
    (hw : |w| ≤ 1 / ((h : ℝ)*T)) : (k : ℝ) * |w| < 1/4 := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hT : 0 < T := by linarith
  have hden : 4*(k:ℝ) < (h:ℝ)*T := by nlinarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw hk) ?_
  rw [← mul_div_assoc, mul_one]
  apply (div_lt_iff₀ (by linarith : 0 < (h:ℝ)*T)).mpr
  linarith

/-- Dyadic threshold values near the two sides of the cut in [0,1). -/
noncomputable def pm187Threshold (A T : ℕ)
    (i : Fin (A+1) × Fin (2*T+1) × Bool) : ℝ :=
  let v := (i.2.1.val : ℝ) / (2^i.1.val * T)
  if i.2.2 then v else 1 - v

noncomputable def pm187V (A T : ℕ) (y : ℝ) :
    Fin (A+1) × Fin (2*T+1) × Bool → Bool :=
  fun i => decide (pm187Threshold A T i ≤ y + 1/2)

/-- Every threshold lies on the finest common grid. -/
theorem pm187Threshold_grid {A T : ℕ} (hT : 0 < T)
    (i : Fin (A+1) × Fin (2*T+1) × Bool) :
    ∃ z : ℤ, pm187Threshold A T i * (2^A * T : ℝ) = z := by
  rcases i with ⟨⟨s,hs⟩,⟨j,hj⟩,b⟩
  have he : (2:ℝ)^A = 2^s * 2^(A-s) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : s ≤ A)]
  have hv : (j:ℝ) / (2^s * T) * (2^A * T) = ((j:ℤ)*2^(A-s) : ℤ) := by
    push_cast
    rw [he]
    field_simp
  cases b
  · refine ⟨(2:ℤ)^A * T - (j:ℤ)*2^(A-s), ?_⟩
    simp only [pm187Threshold, Bool.false_eq_true, ite_false, sub_mul, one_mul, hv]
    push_cast
    rfl
  · exact ⟨(j:ℤ)*2^(A-s), by simpa [pm187Threshold] using hv⟩

theorem pm187V_of_floor {A T : ℕ} {a b : ℝ} (hT : 0 < T)
    (h : ⌊(a+1/2)*(2^A*T)⌋ = ⌊(b+1/2)*(2^A*T)⌋) :
    pm187V A T a = pm187V A T b := by
  funext i
  obtain ⟨z,hz⟩ := pm187Threshold_grid hT i
  have hd : 0 < (2:ℝ)^A * T := by positivity
  have he (u : ℝ) : pm187Threshold A T i ≤ u + 1/2 ↔ z ≤ ⌊(u+1/2)*(2^A*T)⌋ := by
    rw [Int.le_floor, ← hz, mul_le_mul_iff_left₀ hd]
  simp only [pm187V, he, h]

theorem pm187DyadicScale (r : ℝ) (hr : r ≤ 1) (A : ℕ) :
    ∃ s ≤ A, r*2^s < 2 ∧ (s = A ∨ 1 ≤ r*2^s) := by
  induction A with
  | zero =>
    exact ⟨0, le_rfl, by simpa using (lt_of_le_of_lt hr (by norm_num : (1:ℝ) < 2)), Or.inl rfl⟩
  | succ A ih =>
    obtain ⟨s,hs,h2,h⟩ := ih
    rcases le_or_gt 1 (r*2^s) with h1 | h1
    · exact ⟨s, Nat.le_succ_of_le hs, h2, Or.inr h1⟩
    · have he := h.resolve_right (not_le.mpr h1)
      subst s
      exact ⟨A+1, le_rfl, by rw [pow_succ]; linarith, Or.inl rfl⟩

theorem pm187NearGrid {l u : ℤ} {x y : ℝ} (hl : (l : ℝ) ≤ x) (hu : x < u)
    (h : ∀ j : ℤ, l ≤ j → j ≤ u → ((j : ℝ) ≤ x ↔ (j : ℝ) ≤ y)) :
    |x - y| ≤ 1 := by
  have hlo : l ≤ ⌊x⌋ := Int.le_floor.mpr hl
  have hhi : ⌊x⌋ < u := Int.floor_lt.mpr hu
  have ly := (h ⌊x⌋ hlo hhi.le).mp (Int.floor_le _)
  have uy : y < ((⌊x⌋+1:ℤ):ℝ) := by
    apply lt_of_not_ge
    intro hge
    have bad := (h (⌊x⌋+1) (by omega) (by omega)).mpr hge
    push_cast at bad
    linarith [Int.lt_floor_add_one x]
  push_cast at uy
  exact abs_le.mpr ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

theorem pm187V_le {A T s j : ℕ} {a b : ℝ}
    (hs : s ≤ A) (hj : j ≤ 2*T) (hV : pm187V A T a = pm187V A T b) (c : Bool) :
    (if c then (j : ℝ)/(2^s * T) else 1 - (j:ℝ)/(2^s * T)) ≤ a+1/2 ↔
    (if c then (j : ℝ)/(2^s * T) else 1 - (j:ℝ)/(2^s * T)) ≤ b+1/2 := by
  let i : Fin (A+1) × Fin (2*T+1) × Bool :=
    ⟨⟨s,by omega⟩,⟨j,by omega⟩,c⟩
  have he := congrFun hV i
  simpa [pm187V,pm187Threshold,i] using he

/-- The adaptive labels control the distance between representatives.
Only the first representative needs a separate range hypothesis. -/
theorem pm187V_width {A T : ℕ} {a b : ℝ} (hT : 0 < T)
    (ha : -1/2 ≤ a ∧ a < 1/2) (_hb : -1/2 ≤ b ∧ b < 1/2)
    (hV : pm187V A T a = pm187V A T b) :
    |a-b| ≤ 1/2^A+(1/2-|a|)/T := by
  have habs : |a| ≤ 1/2 := abs_le.mpr ⟨by linarith, ha.2.le⟩
  have hr : 0 ≤ 1/2-|a| := sub_nonneg.mpr habs
  obtain ⟨s,hs,h2,hl⟩ := pm187DyadicScale (1/2-|a|) (by linarith [abs_nonneg a]) A
  let D := (2:ℝ)^s * T
  have hd : 0 < D := by unfold D; positivity
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hf : (1/2-|a|)*D < 2*T := by
    rw [show (1/2-|a|)*D = ((1/2-|a|)*2^s)*T by unfold D; ring]
    exact mul_lt_mul_of_pos_right h2 ht
  have hxy : |(a-b)*D| ≤ 1 := by
    rcases le_or_gt a 0 with h | h
    · rw [abs_of_nonpos h] at hf
      rw [show (a-b)*D = (a+1/2)*D - (b+1/2)*D by ring]
      apply pm187NearGrid (l := 0) (u := (2:ℤ)*T)
      · rw [Int.cast_zero]
        exact mul_nonneg (by linarith) hd.le
      · push_cast
        linarith
      · intro j hj hju
        have hjn : j.toNat ≤ 2*T := by omega
        have hg := pm187V_le hs hjn hV true
        have hcast : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
        simp only [ite_true,hcast] at hg
        rw [← div_le_iff₀ hd, ← div_le_iff₀ hd]
        exact hg
    · rw [abs_of_pos h] at hf
      rw [show (a-b)*D = (a-1/2)*D - (b-1/2)*D by ring]
      apply pm187NearGrid (l := -((2:ℤ)*T)) (u := 0)
      · push_cast
        linarith
      · rw [Int.cast_zero]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr ha.2) hd
      · intro j hj hju
        have hjn : (-j).toNat ≤ 2*T := by omega
        have hg := pm187V_le hs hjn hV false
        have hcast : ((-j).toNat : ℝ) = -(j:ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -j by omega)
        have he (x : ℝ) : 1 - -(j : ℝ)/D ≤ x + 1/2 ↔ (j:ℝ) ≤ (x-1/2)*D := by
          rw [neg_div, sub_neg_eq_add, ← div_le_iff₀ hd]
          constructor <;> intro <;> linarith
        simp only [Bool.false_eq_true,ite_false,hcast] at hg
        exact (he a).symm.trans (hg.trans (he b))
  rw [abs_mul, abs_of_pos hd] at hxy
  refine (le_div_iff₀ hd |>.mpr hxy).trans ?_
  rcases hl with rfl | hl
  · have ht1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    refine le_add_of_le_of_nonneg ?_ (div_nonneg hr ht.le)
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) ht1
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [show 1 / D = 1 / (2:ℝ)^s / T by unfold D; field_simp]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^s)).mpr hl) ht.le

/-- A repeated uniform cell bounds the actual displacement of the unit representatives. -/
theorem pm187U_width {L T : ℕ} {a b : ℝ} (hL : 0 < L) (hT : 0 < T)
    (h : ⌊((L*T:ℕ):ℝ)*a⌋ = ⌊((L*T:ℕ):ℝ)*b⌋) :
    |a-b| ≤ 1/((L:ℝ)*T) := by
  let D : ℝ := ((L*T:ℕ):ℝ)
  have hd : 0 < D := by unfold D; positivity
  have hu := Int.lt_floor_add_one (D*a)
  have hl := Int.floor_le (D*a)
  change ⌊D*a⌋ = ⌊D*b⌋ at h
  rw [h] at hu hl
  have he : |a-b| * D ≤ 1 := by
    rw [← abs_of_pos hd, ← abs_mul]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (D*b)], by linarith [Int.floor_le (D*b)]⟩
  exact (le_div_iff₀ (by positivity : 0 < (L:ℝ)*T)).mpr
    (by simpa only [D,Nat.cast_mul] using he)

/-- The adaptive cell width is at most a quarter with the parameters below. -/
theorem pm187Narrow {A T k : ℕ} (hA : 3 ≤ A) (hk : 1 ≤ k) (hkT : 4*k < T) (y : ℝ) :
    (1:ℝ)/2^A + (1/2-|y|)/T < 1/4 := by
  have hT : (4:ℝ) < T := by exact_mod_cast (show 4 < T by omega)
  have he : (1:ℝ)/2^A ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) (by
      rw [show (8:ℝ) = 2^3 by norm_num]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hA)
  have hd : (1/2-|y|)/T < 1/8 := by
    apply (div_lt_iff₀ (by linarith : (0:ℝ) < T)).mpr
    linarith [abs_nonneg y]
  linarith

/-- This variant takes arbitrary representatives and their congruences. -/
theorem pm187CoordinateCut {k h j₀ L T A : ℕ} {a d c : ℝ} {x y : ℕ → ℝ}
    (hh : 1 ≤ h) (hj₀ : j₀+h < k) (hL : 0 < L) (hdvd : h ∣ L)
    (hA : 3 ≤ A) (hkT : 4*k < T)
    (hx : ∀ j < k, ∃ z : ℤ, a + (j : ℝ)*d - x j = z)
    (hxy : ∀ j < k, ∃ z : ℤ, (L : ℝ)*x j + c - y j = z)
    (hy : ∀ j < k, -1/2 ≤ y j ∧ y j < 1/2)
    (hu : ⌊((L*T:ℕ):ℝ)*x (j₀+h)⌋ = ⌊((L*T:ℕ):ℝ)*x j₀⌋)
    (hv : pm187V A T (y (j₀+h)) = pm187V A T (y j₀)) :
    ∃ w : ℝ, |w| ≤ 1 / ((h:ℝ)*T) ∧
      ∀ j < k, |y 0 + (j:ℝ)*w| ≤ 1 ∧
        |(y 0 + (j:ℝ)*w)^2 - (y j)^2| ≤ 4*(k:ℝ)*(1/2^A) := by
  have hk : 0 < k := by omega
  have hT : 0 < T := by omega
  have ht : 0 < (T:ℝ) := by positivity
  have hkt : 4*(k:ℝ) < (T:ℝ) := by exact_mod_cast hkT
  have hwid : |y (j₀+h) - y j₀| ≤ 1/2^A+(1/2-|y j₀|)/T := by
    rw [abs_sub_comm]
    exact pm187V_width hT (hy j₀ (by omega)) (hy (j₀+h) hj₀) hv.symm
  obtain ⟨w,hw,hi⟩ := pm187SmallStep hh hj₀ hL hdvd ht hx hxy (pm187U_width hL hT hu)
  have hd := pm187ShortDrift hh hkt hw
  have herr := pm187Cut hh hj₀ (by positivity : (0:ℝ) < 1/2^A) ht (by linarith)
    hd hy hi hwid (pm187Narrow hA hk hkT _)
  refine ⟨w,hw,fun j hj => ⟨?_,herr j hj⟩⟩
  have hy₀ : |y 0| ≤ 1/2 := abs_le.mpr ⟨by linarith [(hy 0 hk).1], (hy 0 hk).2.le⟩
  have hj' := pm187Drift hj hk w
  simp only [Nat.cast_zero,sub_zero] at hj'
  exact (abs_add_le _ _).trans (by linarith)

/-- The uniform cell of the undilated coordinate. -/
noncomputable def pm187U (L T : ℕ) (z : ℝ) : ℤ :=
  ⌊((L*T:ℕ):ℝ) * Int.fract z⌋

/-- The centered coordinate of the dilated orbit. -/
noncomputable def pm187Y (L : ℕ) (z : ℝ) : ℝ :=
  Int.fract ((L:ℝ)*z) - 1/2

theorem pm187Y_range (L : ℕ) (z : ℝ) : -1/2 ≤ pm187Y L z ∧ pm187Y L z < 1/2 := by
  unfold pm187Y
  exact ⟨by linarith [Int.fract_nonneg ((L:ℝ)*z)], by linarith [Int.fract_lt_one ((L:ℝ)*z)]⟩

theorem pm187Y_eq (L : ℕ) (z : ℝ) :
    ∃ i : ℤ, (L:ℝ) * Int.fract z + -(1/2) - pm187Y L z = i := by
  refine ⟨⌊(L:ℝ)*z⌋ - L * ⌊z⌋, ?_⟩
  unfold pm187Y Int.fract
  push_cast
  ring

/-- With both repeated cell labels, the centered squared coordinates are uniformly
approximated by a single quadratic with bounded linear lift. -/
theorem pm187OrbitCut {k h j₀ L T A : ℕ} {a d : ℝ}
    (hh : 1 ≤ h) (hj₀ : j₀+h < k) (hL : 0 < L) (hdvd : h ∣ L)
    (hA : 3 ≤ A) (hkT : 4*k < T)
    (hu : pm187U L T (a+((j₀+h:ℕ):ℝ)*d) = pm187U L T (a+(j₀:ℝ)*d))
    (hv : pm187V A T (pm187Y L (a+((j₀+h:ℕ):ℝ)*d)) = pm187V A T (pm187Y L (a+(j₀:ℝ)*d))) :
    ∃ w : ℝ, |w| ≤ 1 / ((h:ℝ)*T) ∧
      ∀ j < k, |pm187Y L a + (j:ℝ)*w| ≤ 1 ∧
        |(pm187Y L a + (j:ℝ)*w)^2 - (pm187Y L (a+(j:ℝ)*d))^2| ≤ 4*(k:ℝ)*(1/2^A) := by
  have hx (j : ℕ) (_ : j < k) : ∃ z : ℤ, a+(j:ℝ)*d - Int.fract (a+(j:ℝ)*d) = z :=
    ⟨⌊a+(j:ℝ)*d⌋, by unfold Int.fract; ring⟩
  have hc := pm187CoordinateCut (x := fun j => Int.fract (a+(j:ℝ)*d))
    (y := fun j => pm187Y L (a+(j:ℝ)*d)) hh hj₀ hL hdvd hA hkT hx
    (fun j _ => pm187Y_eq L _) (fun j _ => pm187Y_range L _) hu hv
  simpa only [Nat.cast_zero, zero_mul, add_zero] using hc

namespace PM187

abbrev Test (i : ℕ) := Fin (depth i+1) × Fin (2*mesh i+1) × Bool
abbrev Glyph (i : ℕ) := ℤ × (Test i → Bool)
noncomputable def glyph (i a : ℕ) : Glyph i :=
  (pm187U (mult i) (mesh i) (phase i a), pm187V (depth i) (mesh i) (coord i a))
noncomputable def profile (a : ℕ) := fun i : ℕ => glyph i a
noncomputable def label (a : ℕ) := Function.invFun profile (profile a)

theorem profile_label (a : ℕ) : profile (label a) = profile a :=
  Function.invFun_eq ⟨a,rfl⟩
theorem glyph_label (i a : ℕ) : glyph i (label a) = glyph i a :=
  congrFun (profile_label a) i
theorem label_eq {a b : ℕ} : label a = label b ↔ ∀ i : ℕ, glyph i a = glyph i b := by
  constructor
  · intro h i
    exact (glyph_label i a).symm.trans ((congrArg (glyph i) h).trans (glyph_label i b))
  · intro h
    exact congrArg (Function.invFun profile) (funext h)

def TailFlat (n a d : ℕ) : Prop :=
  ∀ i ≥ stop n, ∀ j < len n, glyph i (a+j*d) = glyph i a

def keyOf (l : ℕ) (b : ℤ) : ℕ := Encodable.encode (l,b)
noncomputable def key (H a : ℕ) := keyOf (label a) ⌊energy (Finset.range H) a⌋
theorem keyOf_inj {l b l' b'} (h : keyOf l b = keyOf l' b') :
    l = l' ∧ b = b' :=
  Prod.mk.inj (Encodable.encode_injective h)

end PM187

namespace PM187

def uMax (n : ℕ) := 2^(500*n^20)
def vMax (n : ℕ) := 2^(200*n^4)
def wMax (n : ℕ) := 2^(5000000*n^36)
def bandMax (n : ℕ) := stop n * wMax n + 6
def fullCost (n : ℕ) :=
  ((len n*(len n+1)*(uMax n+1)+1)^3 * (len n*(len n+1)*(vMax n+1)+1)^3)^stop n
def repCost (n : ℕ) :=
  len n * ((len n+1)^2 * (len n*(2*(len n+2)+1)+1)^4 *
    (len n*(len n+1)*(vMax n+1)+1)^3)^stop n
def regCost (n : ℕ) := period (stop n) * start (n+1) * len n * 5
def altCost (n : ℕ) := fullCost n * base (cut n) * base (cut n) *
  (len n*(2*bandMax n+1)+1)^4

end PM187

namespace PM187

abbrev Point := ℕ × ℕ × Finset ℕ
abbrev Trace := Finset Point

noncomputable def keysAt (l : ℕ) (b : ℤ) : Finset ℕ :=
  (Finset.Icc (b-2) (b+2)).image (keyOf l)

noncomputable def form {m : ℕ} (L : Fin m → ℕ) (V : Fin m → ℤ) : Trace :=
  Finset.univ.image fun j => (j.val,L j,keysAt (L j) (V j))

noncomputable def word (n a d : ℕ) : Fin (len n) → ℕ := fun j => label (a+j.val*d)
noncomputable def sig (n a d : ℕ) (P : ℕ → ℝ) : Trace :=
  form (word n a d) (fun j => ⌊P j.val⌋)

def Fits (n H a d : ℕ) (P : ℕ → ℝ) : Prop :=
  ∀ j < len n, |energy (Finset.range H) (a+j*d) - P j| < 2

def Shape (U : Trace) : Prop :=
  U.Nonempty ∧ (∀ p ∈ U, p.2.2.Nonempty ∧ p.2.2.card ≤ 5) ∧
  ∀ v : ℕ, (U.filter (fun p => v ∈ p.2.2)).card ≤ 2

def Rich (U : Trace) (C : Finset ℕ) : Prop :=
  ∀ b : Bool, U.card ≤ 6 * (U.filter (fun p => decide (p.2.1 ∈ C) = b)).card

def Long (n a d : ℕ) : Prop :=
  ∀ i < len n, ∀ j < len n, i < j → j-i ≤ small n → label (a+i*d) ≠ label (a+j*d)

def Reg (n a d : ℕ) (P : ℕ → ℝ) : Prop :=
  ∃ t : ℤ, ∀ j < len n, P j = (t:ℝ) + energy (Finset.range (stop n)) (a+j*d)

def Alt (n a d : ℕ) (P : ℕ → ℝ) : Prop :=
  (∃ c b p : ℝ, ∀ j < len n,
    P j = energy (Finset.range (cut n)) (a+j*d) + c + b*(j:ℝ) + p*(j:ℝ)^2) ∧
  (∀ j < len n, ∀ k < len n, |P j - P k| ≤ ((stop n * wMax n : ℕ):ℝ))

theorem keysAt_mem {l v : ℕ} {b : ℤ} :
    v ∈ keysAt l b ↔ ∃ z : ℤ, |b-z| ≤ 2 ∧ keyOf l z = v := by
  simp only [keysAt, Finset.mem_image, Finset.mem_Icc, abs_le]
  exact exists_congr (fun z => by omega)

theorem sig_card (n a d : ℕ) (P : ℕ → ℝ) : (sig n a d P).card = len n := by
  unfold sig form
  rw [Finset.card_image_of_injective _ (by
    intro i j he
    exact Fin.ext (congrArg Prod.fst he)), Finset.card_univ, Fintype.card_fin]

theorem sig_mem {n a d : ℕ} {P : ℕ → ℝ} {p : Point} :
    p ∈ sig n a d P ↔ ∃ j < len n,
      p = (j,label (a+j*d),keysAt (label (a+j*d)) ⌊P j⌋) := by
  unfold sig form word
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨j.val,j.isLt,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩

theorem sig_anchor {n a d v : ℕ} {P : ℕ → ℝ}
    (h : v ∈ (sig n a d P).biUnion (fun p => p.2.2)) :
    ∃ j < len n, ∃ z : ℤ, |⌊P j⌋-z| ≤ 2 ∧ keyOf (label (a+j*d)) z = v := by
  obtain ⟨p,hp,hv⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := sig_mem.mp hp
  exact ⟨j,hj,keysAt_mem.mp hv⟩

end PM187

theorem pm187PolyAt (n C p q : ℕ) (hn : 1 ≤ n) (hC : C ≤ n) (hpq : p < q) :
    C * n^p ≤ n^q := by
  calc
    _ ≤ n * n^p := Nat.mul_le_mul_right _ hC
    _ = n^(p+1) := (pow_succ' n p).symm
    _ ≤ n^q := Nat.pow_le_pow_right hn hpq

theorem pm187Poly (C p q : ℕ) (hpq : p < q) :
    ∀ᶠ n : ℕ in Filter.atTop, C * n^p ≤ n^q := by
  filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop C]
    with n hn hC
  exact pm187PolyAt n C p q hn hC hpq

theorem pm187Growth (a : ℝ) (ha : 1 < a) (C p q d : ℕ)
    (hpq : p < q) (hd : 0 < d) :
    ∀ᶠ n : ℕ in Filter.atTop, (2:ℝ)^(C*n^p) ≤ a^(n^q/d) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2:ℝ) ha
  filter_upwards [pm187Poly (k*C*d) p q hpq] with n hn
  calc
    _ ≤ (a^k)^(C*n^p) := pow_le_pow_left₀ (by norm_num) hk.le _
    _ = a^(k*(C*n^p)) := (pow_mul a k _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ ha.le
      rw [Nat.le_div_iff_mul_le hd]
      exact le_trans (le_of_eq (by ring)) hn

theorem pm187Compare (a b : ℝ) (ha : 1 < a) (hab : a < b) (C d q : ℕ)
    (hq : 0 < q) (hd : 0 < d) :
    ∀ᶠ n : ℕ in Filter.atTop, (C:ℝ)*a^(n^q/d) ≤ b^(n^q/d) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hba : 1 < b/a := (one_lt_div ha0).mpr hab
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C:ℝ) hba
  filter_upwards [pm187Poly (k*d) 0 q hq] with n hn
  have hkn : k ≤ n^q/d := by
    rw [Nat.le_div_iff_mul_le hd]
    simpa only [pow_zero,mul_one] using hn
  have h := hk.le.trans (pow_le_pow_right₀ hba.le hkn)
  rw [div_pow] at h
  exact (le_div_iff₀ (pow_pos ha0 _)).mp h

theorem pm187Binomial (n c p : ℕ) (hn : 1 ≤ n) :
    (n+c)^p ≤ n^p + (1+c)^p*n^(p-1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rcases p with _|p
    · simp
    have h : n+c ≤ (1+c)*n := by
      have := Nat.mul_le_mul_left c hn
      rw [add_mul,one_mul]
      omega
    have hb : (n+c)^(p+1) ≤ (1+c)^(p+1)*n^(p+1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h _
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc
      _ = n*(n+c)^(p+1) + c*(n+c)^(p+1) := by rw [pow_succ', add_mul]
      _ ≤ n*(n^(p+1) + (1+c)^(p+1)*n^p) + c*((1+c)^(p+1)*n^(p+1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left n ih) (Nat.mul_le_mul_left c hb)
      _ = _ := by ring

theorem pm187BinomialSub (n c p : ℕ) (hn : 1 ≤ n) :
    (n+c)^p - n^p ≤ (1+c)^p*n^(p-1) := by
  have h := pm187Binomial n c p hn
  omega

namespace PM187

theorem base_strictMono : StrictMono base := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hij (by decide : 10 ≠ 0))
      (by decide : 0 < 144))

theorem start_strictMono : StrictMono start := by
  intro n m hnm
  exact base_strictMono (Nat.pow_lt_pow_left hnm (by decide : 4 ≠ 0))

theorem start_eq (n : ℕ) : start n = 2^(144*n^40) := by
  unfold start base
  rw [← pow_mul]

theorem mult_le (i : ℕ) : mult i ≤ 2^(4*i^5) := by
  have hi : i ≤ 2^i := Nat.lt_two_pow_self.le
  calc
    _ ≤ (i^4)^(i^4) := Nat.factorial_le_pow _
    _ ≤ ((2^i)^4)^(i^4) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hi 4) _
    _ = 2^(4*i^5) := by rw [← pow_mul, ← pow_mul]; congr 1; ring

theorem period_le (i : ℕ) : period i ≤ 2^(148*i^10) := by
  have h : i^5 ≤ i^10 := by
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · decide
    · exact Nat.pow_le_pow_right hi (by decide)
  calc
    _ ≤ 2^(4*i^5) * 2^(144*i^10) := Nat.mul_le_mul_right _ (mult_le i)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem stop_le_add (n : ℕ) : stop n ≤ (n+5)^4 := by
  have h : (n+5)^4 = stop n + (16*(n+1)^3 + 96*(n+1)^2 + 256*(n+1)) := by
    unfold stop
    ring
  rw [h]
  exact Nat.le_add_right _ _

theorem stop_le : ∀ᶠ n : ℕ in Filter.atTop, stop n ≤ 2*n^4 := by
  filter_upwards [Filter.eventually_ge_atTop 1, pm187Poly (6^4) 3 4 (by decide)]
    with n hn hn'
  have h : (n+5)^4 ≤ n^4 + 6^4*n^3 := pm187Binomial n 5 4 hn
  exact (stop_le_add n).trans (h.trans (by omega))

theorem period_stop_le : ∀ᶠ n : ℕ in Filter.atTop, period (stop n) ≤ 2^(180*n^40) := by
  filter_upwards [Filter.eventually_ge_atTop 1, pm187Poly (148*6^40) 39 40 (by decide)]
    with n hn hn'
  apply (period_le (stop n)).trans
  apply Nat.pow_le_pow_right (by decide)
  have h : (stop n)^10 ≤ (n+5)^40 := by
    have h := Nat.pow_le_pow_left (stop_le_add n) 10
    rw [← pow_mul] at h
    exact h
  have hb : (n+5)^40 ≤ n^40 + 6^40*n^39 := pm187Binomial n 5 40 hn
  omega

theorem start_succ_le : ∀ᶠ n : ℕ in Filter.atTop, start (n+1) ≤ 2^(180*n^40) := by
  filter_upwards [period_stop_le] with n hn
  calc
    _ ≤ base (stop n) := base_strictMono.monotone (Nat.le_add_right _ 256)
    _ ≤ period (stop n) := Nat.le_mul_of_pos_left _ (mult_pos _)
    _ ≤ _ := hn

theorem period_cut_le : ∀ᶠ n : ℕ in Filter.atTop, period (cut n) ≤ 2^(200*n^30) := by
  apply Filter.Eventually.of_forall
  intro n
  apply (period_le (cut n)).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold cut
  rw [← pow_mul]
  exact Nat.mul_le_mul_right _ (by decide : 148 ≤ 200)

theorem mult_mesh_le : ∀ᶠ n : ℕ in Filter.atTop, ∀ i < stop n,
    mult i * mesh i ≤ 2^(500*n^20) := by
  filter_upwards [stop_le, Filter.eventually_ge_atTop 1] with n hn hn' i hi
  have hb : i ≤ 2*n^4 := hi.le.trans hn
  have hp : i^5 ≤ 32*n^20 := by
    have h := Nat.pow_le_pow_left hb 5
    rw [mul_pow, ← pow_mul] at h
    exact h
  have h4 : n^4 ≤ n^20 := Nat.pow_le_pow_right hn' (by decide)
  apply (Nat.mul_le_mul_right (mesh i) (mult_le i)).trans
  unfold mesh
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_mesh_exp (i : ℕ) : (depth i + 1) * (2*mesh i + 1) * 2 ≤ 2^(18+10*i) := by
  have hi : i ≤ 2^i := Nat.lt_two_pow_self.le
  have hdepth : depth i + 1 ≤ 2^(15+9*i) := by
    have h9 : i^9 ≤ (2^i)^9 := Nat.pow_le_pow_left hi 9
    rw [← pow_mul, Nat.mul_comm i] at h9
    have hh : 0 < 2^(9*i) := Nat.pow_pos (by decide)
    unfold depth
    rw [pow_add]
    omega
  have hmesh : 2*mesh i + 1 ≤ 2^(2+i) := by
    have hh := mesh_pos i
    unfold mesh at *
    rw [pow_add]
    omega
  calc
    _ ≤ 2^(15+9*i) * 2^(2+i) * 2^1 := by
      rw [pow_one]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hdepth hmesh)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

theorem depth_mesh_le : ∀ᶠ n : ℕ in Filter.atTop, ∀ i < stop n,
    (depth i + 1) * (2*mesh i + 1) * 2 ≤ 2^(200*n^4) := by
  filter_upwards [stop_le, Filter.eventually_ge_atTop 1] with n hn hn' i hi
  have h4 : 0 < n^4 := Nat.pow_pos hn'
  exact (depth_mesh_exp i).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem wt_le : ∀ᶠ n : ℕ in Filter.atTop, ∀ i < stop n, wt i ≤ 2^(5000000*n^36) := by
  filter_upwards [stop_le] with n hn i hi
  have hp : i^9 ≤ 512*n^36 := by
    have h := Nat.pow_le_pow_left (hi.le.trans hn) 9
    rw [mul_pow, ← pow_mul] at h
    exact h
  unfold wt
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem len_mesh_lt : ∀ᶠ n : ℕ in Filter.atTop, 4 * len n < mesh (cut n) := by
  filter_upwards [Filter.eventually_ge_atTop 1, pm187Poly 49 1 3 (by decide)]
    with n hn hh
  rw [pow_one] at hh
  have h : n^40 ≤ (2^n)^40 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  calc
    4 * len n = 144*n^40 := by unfold len; rw [← Nat.mul_assoc]
    _ ≤ 2^8*(2^n)^40 := Nat.mul_le_mul (by decide) h
    _ < mesh (cut n) := by
      rw [← pow_mul, ← pow_add]
      unfold mesh cut
      exact Nat.pow_lt_pow_right (by decide) (by omega)

end PM187

namespace PM187

theorem start_len_le : ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ, start n ≤ d →
    2*len n ≤ ⌊(1-(1/2:ℝ))*Real.log d/Real.log 2⌋₊+1 := by
  apply Filter.Eventually.of_forall
  intro n d hd
  apply Nat.le_succ_of_le
  apply Nat.le_floor
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  rw [start_eq] at hd
  have hl : (2:ℝ)^(144*n^40) ≤ d := by exact_mod_cast hd
  have hh := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hh
  unfold len
  push_cast at hh ⊢
  linarith only [hh]

theorem bracket (n d : ℕ) (hd : start n ≤ d) (hd' : d < start (n+1)) :
    ∃ h : ℕ, n^4 ≤ h ∧ h < (n+1)^4 ∧ base h ≤ d ∧ d < base (h+1) := by
  have ex : ∃ j : ℕ, d < base j := ⟨(n+1)^4,hd'⟩
  have htop : Nat.find ex ≤ (n+1)^4 := Nat.find_min' ex hd'
  have hbot : n^4 < Nat.find ex := by
    by_contra! h
    exact (Nat.find_spec ex).not_ge ((base_strictMono.monotone h).trans hd)
  refine ⟨Nat.find ex - 1,by omega,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min ex (by omega))
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]
    exact Nat.find_spec ex

theorem two_step_power (h p : ℕ) :
    (h+2)^(p+1) ≤ h^(p+1) + 2*(p+1)*(h+2)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hstep : h * (h+2)^p ≤ (h+2)^(p+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    calc
      (h+2)^(p+1+1) = h*(h+2)^(p+1) + 2*(h+2)^(p+1) := by
        rw [pow_succ',add_mul]
      _ ≤ h*(h^(p+1) + 2*(p+1)*(h+2)^p) + 2*(h+2)^(p+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left h ih) _
      _ = h^(p+1+1) + 2*(p+1)*(h*(h+2)^p) + 2*(h+2)^(p+1) := by ring
      _ ≤ h^(p+1+1) + 2*(p+1)*(h+2)^(p+1) + 2*(h+2)^(p+1) := by
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hstep) _) _
      _ = _ := by ring

theorem base_ratio (h : ℕ) :
    2^(2432*(h+2)^9) * (base (h+2))^2 ≤ wt (h+2) * (base h)^2 := by
  have hp : (h+2)^10 ≤ h^10 + 20*(h+2)^9 := two_step_power h 9
  unfold base wt
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem base_step (h n : ℕ) (hn : cut n ≤ h) :
    mesh (cut n) * base (h+1) ≤ base (h+2) := by
  have hk : cut n ≤ (h+1)^9 := (hn.trans (Nat.le_succ _)).trans
    (Nat.le_self_pow (by decide : 9 ≠ 0) _)
  have hstep : (h+1)^10 + (h+1)^9 ≤ (h+2)^10 := by
    calc
      _ = (h+2)*(h+1)^9 := by ring
      _ ≤ (h+2)*(h+2)^9 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = _ := (pow_succ' _ 9).symm
  unfold mesh base
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem low_sum (n : ℕ) (hn : 1 ≤ n) (hg : 8192*n^27 ≤ n^36) :
    9 + (∑ j ∈ Finset.range (cut n), wt j) < 2^(2432*n^36) := by
  have hsum : ∑ j ∈ Finset.range (cut n), wt j ≤ (cut n)*2^(8192*n^27) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (cut n), 2^(8192*n^27) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j^9 ≤ n^27 := by
          have h := Nat.pow_le_pow_left (Finset.mem_range.mp hj).le 9
          unfold cut at h
          rw [← pow_mul] at h
          exact h
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8192 hj')
      _ = _ := by simp
  have hsize : cut n ≤ 2^(n*3) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h9 : 9 ≤ 2^(n*3+8192*n^27) := by
    have h27 : 0 < n^27 := Nat.pow_pos hn
    exact (show 9 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hn36 : n ≤ n^36 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ 2^(n*3+8192*n^27) + 2^(n*3)*2^(8192*n^27) :=
      Nat.add_le_add h9 (hsum.trans (Nat.mul_le_mul_right _ hsize))
    _ = 2^(n*3+8192*n^27+1) := by rw [← pow_add, pow_succ 2 (n*3+8192*n^27), Nat.mul_two]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem dominating : ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ, start n ≤ d → d < start (n+1) →
    ∃ i : ℕ, cut n ≤ i ∧ i < stop n ∧ (len n : ℝ) * |(d : ℝ) / base i| < 1/2 ∧
      9 + (∑ j ∈ Finset.range (cut n), (wt j:ℝ)) < (wt i:ℝ) * ((d:ℝ) / base i)^2 := by
  filter_upwards [Filter.eventually_ge_atTop 1, pm187Poly 8192 27 36 (by decide),
    len_mesh_lt] with n hn hg hlen d hd hd'
  obtain ⟨h,hl,hu,hlo,hhi⟩ := bracket n d hd hd'
  have hn4 : cut n ≤ n^4 := Nat.pow_le_pow_right hn (by decide : 3 ≤ 4)
  have hb : 0 < (base (h+2) : ℝ) := by exact_mod_cast base_pos (h+2)
  refine ⟨h+2, by omega, by unfold stop; omega, ?_, ?_⟩
  · have hm := base_step h n (hn4.trans hl)
    have he : 2 * len n * d < base (h+2) := by
      apply lt_of_lt_of_le _ hm
      exact Nat.mul_lt_mul_of_lt_of_le (by omega) hhi.le (base_pos _)
    have he' : 2*(len n:ℝ)*d < (base (h+2):ℝ) := by exact_mod_cast he
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_lt_iff₀ hb]
    linarith only [he']
  · have step : n^36 ≤ (h+2)^9 := by
      have h' := Nat.pow_le_pow_left (hl.trans (Nat.le_add_right h 2)) 9
      rw [← pow_mul] at h'
      exact h'
    have hlow : 9 + (∑ j ∈ Finset.range (cut n), wt j) < 2^(2432*(h+2)^9) :=
      (low_sum n hn hg).trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ step))
    have he : (9 + (∑ j ∈ Finset.range (cut n), wt j)) * (base (h+2))^2 <
        wt (h+2)*d^2 := by
      calc
        _ < 2^(2432*(h+2)^9) * (base (h+2))^2 :=
          Nat.mul_lt_mul_of_pos_right hlow (Nat.pow_pos (base_pos _))
        _ ≤ wt (h+2)*(base h)^2 := base_ratio h
        _ ≤ wt (h+2)*d^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos hb 2)]
    exact_mod_cast he

end PM187

namespace PM187

/-- A block above the possible common differences. -/
def flatBlock (n : ℕ) := base ((n+1)^4+1)

theorem flatBlock_pos (n : ℕ) : 0 < flatBlock n := base_pos _

theorem flat_gap {u i r : ℕ} (h : u+r ≤ i) : u^10 + r*i^9 ≤ i^10 := by
  have h' := Nat.pow_le_pow_left (show u ≤ i by omega) 9
  rw [pow_succ' u 9, pow_succ' i 9]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left u h') _).trans
    (by rw [← add_mul]; exact Nat.mul_le_mul_right _ h)

/-- The span of two adjacent length-len segments is smaller than one block. -/
theorem flat_span {n : ℕ} (hn : 72 ≤ n) : 2*len n*start (n+1) < flatBlock n := by
  have hn2 : n < 2^n := Nat.lt_two_pow_self
  have hlen : 2*len n < 2^(41*n) := by
    calc
      2*len n = 72*n^40 := by unfold len; ring
      _ < 2^n*n^40 := Nat.mul_lt_mul_of_pos_right (hn.trans_lt hn2)
        (pow_pos (by omega : 0 < n) _)
      _ ≤ 2^n*(2^n)^40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2.le _)
      _ = 2^(41*n) := by rw [← pow_mul, ← pow_add, show n+n*40=41*n by omega]
  let u := (n+1)^4
  have hu : n ≤ (u+1)^9 := by
    have hu₁ : n+1 ≤ u := Nat.le_self_pow (by decide : 4 ≠ 0) (n+1)
    exact le_trans (by omega) (Nat.le_self_pow (by decide : 9 ≠ 0) (u+1))
  have he : 41*n + 144*u^10 ≤ 144*(u+1)^10 := by
    have hg := flat_gap (u := u) (r := 1) (i := u+1) le_rfl
    omega
  refine (Nat.mul_lt_mul_of_pos_right hlen (base_pos ((n+1)^4))).trans_le ?_
  change 2^(41*n)*2^(144*u^10) ≤ 2^(144*(u+1)^10)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

/-- A whole block aligns even with the finest adaptive grid on each tail coordinate. -/
theorem flat_dvd {n i : ℕ} (hi : stop n ≤ i) :
    (2^(depth i) * mesh i) * flatBlock n ∣ base i := by
  let u := (n+1)^4+1
  have hu : u+255 ≤ i := by unfold u; unfold stop at hi; omega
  have he : depth i + i + 144*u^10 ≤ 144*i^10 := by
    have hg := flat_gap hu
    have hip := Nat.le_self_pow (by decide : 9 ≠ 0) i
    unfold depth
    omega
  change 2^(depth i) * 2^i * 2^(144*u^10) ∣ 2^(144*i^10)
  rw [← pow_add, ← pow_add]
  exact Nat.pow_dvd_pow _ he

/-- A tail summand, multiplied by the largest possible span, decays geometrically. -/
theorem flat_weight {n i : ℕ} (hn : 72 ≤ n) (hi : stop n ≤ i) :
    wt i * len n * start (n+1) * 2^(i+4) ≤ base i := by
  have hspan : len n * start (n+1) ≤ flatBlock n :=
    le_trans (Nat.mul_le_mul_right _ (by omega : len n ≤ 2*len n)) (flat_span hn).le
  have hw : wt i * 2^(i+4) ≤ 2^(depth i) * mesh i := by
    unfold wt depth mesh
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hip := Nat.le_self_pow (by decide : 9 ≠ 0) i
    unfold stop at hi
    omega
  calc
    _ = wt i * 2^(i+4) * (len n * start (n+1)) := by ring
    _ ≤ (2^(depth i) * mesh i) * flatBlock n := Nat.mul_le_mul hw hspan
    _ ≤ _ := Nat.le_of_dvd (base_pos i) (flat_dvd hi)

/-- Two successive intervals spanning at most one block cannot both straddle a boundary. -/
theorem flat_half {m d B : ℕ} (hB : 0 < B) (hspan : 2*m*d ≤ B) (a : ℕ) :
    ∃ off ≤ m, let b := a+off*d
               ∀ j < m, (b+j*d)/B = b/B := by
  by_cases h : (a+m*d)/B = a/B
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [zero_mul, add_zero]
    intro j hj
    exact le_antisymm ((Nat.div_le_div_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right d hj.le) a)).trans_eq h)
      (Nat.div_le_div_right (Nat.le_add_right _ _))
  · have hstep : a/B + 1 ≤ (a+m*d)/B := Nat.succ_le_of_lt
      (lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_add_right a (m*d))) (Ne.symm h))
    refine ⟨m, le_rfl, ?_⟩
    intro b j hj
    have hsum : b+j*d ≤ a+B := by
      unfold b
      have := Nat.mul_le_mul_right d hj.le
      rw [Nat.mul_assoc] at hspan
      omega
    exact le_antisymm ((Nat.div_le_div_right hsum).trans
      ((Nat.add_div_right a hB).le.trans hstep))
      (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem flat_div_of_dvd {a b M N : ℕ} (h : a/M = b/M) (hdvd : M ∣ N) :
    a/N = b/N := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem flat_floor_div (a M : ℕ) (hM : 0 < M) :
    ⌊(a:ℝ)/M⌋ = ((a/M : ℕ):ℤ) := by
  have hr : (0:ℝ) < M := by positivity
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · rw [le_div_iff₀ hr]
    exact_mod_cast Nat.div_mul_le_self a M
  · rw [div_lt_iff₀ hr]
    have hu : a < (a/M+1)*M := by
      rw [add_mul, one_mul]
      have := Nat.mod_lt a hM
      have := Nat.div_add_mod' a M
      omega
    exact_mod_cast hu

theorem flat_floor_eq {a b M N : ℕ} (hN : 0 < N) (h : a/M = b/M) (hdvd : M ∣ N) :
    ⌊(a:ℝ)/N⌋ = ⌊(b:ℝ)/N⌋ := by
  rw [flat_floor_div a N hN, flat_floor_div b N hN, flat_div_of_dvd h hdvd]

/-- Refine a common block into a denominator of the subdivided circle. -/
theorem flat_fract {a b M N R : ℕ} (hN : 0 < N) (h : a/M = b/M)
    (hdvd : R*M ∣ N) :
    ⌊(R:ℝ) * Int.fract ((a:ℝ)/N)⌋ = ⌊(R:ℝ) * Int.fract ((b:ℝ)/N)⌋ := by
  have he := flat_floor_eq hN h (dvd_trans (dvd_mul_left M R) hdvd)
  obtain ⟨q,hq⟩ := hdvd
  let D := M*q
  have hn : N = R*D := by rw [hq,Nat.mul_assoc]
  have hp : 0 < R*D := by rwa [←hn]
  have hR := Nat.pos_of_mul_pos_right hp
  have hD := Nat.pos_of_mul_pos_left hp
  have hf (t : ℕ) :
      ⌊(R:ℝ) * Int.fract ((t:ℝ)/N)⌋ = ⌊(t:ℝ)/D⌋ - (R:ℤ) * ⌊(t:ℝ)/N⌋ := by
    have ht : (R:ℝ) * ((t:ℝ)/N) = (t:ℝ)/D := by
      rw [hn, Nat.cast_mul]
      field_simp
    rw [Int.fract, mul_sub, ht, ← Int.floor_sub_intCast]
    push_cast
    rfl
  rw [hf a, hf b, he, flat_floor_eq hD h (dvd_mul_right M q)]

theorem flat_base_dvd {n i : ℕ} (hi : stop n ≤ i) : flatBlock n ∣ base i :=
  dvd_trans (dvd_mul_left _ _) (flat_dvd hi)

theorem flat_glyph {n i a b : ℕ} (hi : stop n ≤ i) (h : a/flatBlock n = b/flatBlock n) :
    glyph i a = glyph i b := by
  have hd := flat_dvd hi
  have hm : mesh i * flatBlock n ∣ base i := by
    rw [Nat.mul_assoc] at hd
    exact dvd_trans (dvd_mul_left _ _) hd
  have hp : mult i * mesh i * flatBlock n ∣ period i := by
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left (mult i) hm
  apply Prod.ext
  · exact flat_fract (period_pos i) h hp
  · apply pm187V_of_floor (mesh_pos i)
    have hf := flat_fract (base_pos i) h hd
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hf
    unfold coord
    rw [sub_add_cancel, sub_add_cancel, mul_comm (Int.fract _), mul_comm (Int.fract _)]
    exact hf

theorem flat_coord_abs (i a : ℕ) : |coord i a| ≤ 1/2 := by
  unfold coord
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg ((a:ℝ) / base i)],
    by linarith [Int.fract_lt_one ((a:ℝ)/base i)]⟩

/-- In one aligned block the fractional parts differ by the true increment. -/
theorem flat_coord_drift {n i a z : ℕ} (hi : stop n ≤ i)
    (h : (a+z)/flatBlock n = a/flatBlock n) :
    |coord i (a+z)^2 - coord i a^2| ≤ (z:ℝ)/base i := by
  have he := flat_floor_eq (base_pos i) h (flat_base_dvd hi)
  have he' : coord i (a+z) - coord i a = (z:ℝ)/base i := by
    unfold coord Int.fract
    rw [he, Nat.cast_add, add_div]
    ring
  have hs : |coord i (a+z) + coord i a| ≤ 1 :=
    (abs_add_le _ _).trans (by linarith [flat_coord_abs i (a+z), flat_coord_abs i a])
  rw [sq_sub_sq, abs_mul, he', abs_of_nonneg (by positivity : 0 ≤ (z:ℝ)/base i)]
  exact mul_le_of_le_one_left (by positivity) hs

theorem flat_weighted_drift {n i a z : ℕ} (hn : 72 ≤ n) (hi : stop n ≤ i)
    (hz : z ≤ len n * start (n+1)) (h : (a+z)/flatBlock n = a/flatBlock n) :
    |(wt i:ℝ) * coord i (a+z)^2 - (wt i:ℝ) * coord i a^2| ≤ (1/2:ℝ)^(i+4) := by
  have hbound : wt i * z * 2^(i+4) ≤ base i := by
    have h' := Nat.mul_le_mul_left (wt i) hz
    rw [← Nat.mul_assoc] at h'
    exact (Nat.mul_le_mul_right _ h').trans (flat_weight hn hi)
  have hp : (0:ℝ) < base i := by exact_mod_cast base_pos i
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (flat_coord_drift hi h) (Nat.cast_nonneg _)).trans ?_
  rw [←mul_div_assoc, one_div_pow, div_le_div_iff₀ hp (by positivity), one_mul]
  exact_mod_cast hbound

theorem flat_geom (u H : ℕ) : (∑ i ∈ Finset.Ico u H, (1/2:ℝ)^(i+4)) ≤ 1/4 := by
  have hg : ∀ r : ℕ, (∑ i ∈ Finset.range r, (1/2:ℝ)^(i+4)) + 2*(1/2:ℝ)^(r+4) = 1/8 := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [Finset.sum_range_succ, show r.succ+4 = r+4+1 by omega, pow_succ _ (r+4)]
      linarith
  have hsub : Finset.Ico u H ⊆ Finset.range H := fun _ hi =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
  linarith [hg H, show (0:ℝ) ≤ (1/2:ℝ)^(H+4) by positivity]

theorem flat_energy {n a z : ℕ} (hn : 72 ≤ n) (hz : z ≤ len n * start (n+1))
    (h : (a+z)/flatBlock n = a/flatBlock n) (H : ℕ) :
    |energy (Finset.Ico (stop n) H) (a+z) - energy (Finset.Ico (stop n) H) a| ≤ 1/4 := by
  unfold energy
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i hi => flat_weighted_drift hn (Finset.mem_Ico.mp hi).1 hz h).trans
      (flat_geom (stop n) H))

/-- The same contiguous half-segment works simultaneously for all upper cutoffs. -/
theorem flat_tail_all {n : ℕ} (hn : 72 ≤ n) (a d : ℕ) (hd : d < start (n+1)) :
    ∃ off ≤ len n, let b := a+off*d
                   TailFlat n b d ∧ ∀ H : ℕ, ∀ j < len n,
                     |energy (Finset.Ico (stop n) H) (b+j*d) -
                       energy (Finset.Ico (stop n) H) b| ≤ 1/4 := by
  have hs := (Nat.mul_le_mul_left (2*len n) hd.le).trans (flat_span hn).le
  obtain ⟨off,ho,h⟩ := flat_half (flatBlock_pos n) hs a
  refine ⟨off,ho,?_⟩
  intro b
  exact ⟨fun _ hi _ hj => flat_glyph hi (h _ hj),
    fun H _ hj => flat_energy hn (Nat.mul_le_mul hj.le hd.le) (h _ hj) H⟩

theorem flat_tail : ∀ᶠ n : ℕ in Filter.atTop, ∀ a d H : ℕ, d < start (n+1) →
    ∃ off ≤ len n, let b := a+off*d
                   TailFlat n b d ∧ ∀ j < len n,
                     |energy (Finset.Ico (stop n) H) (b+j*d) -
                       energy (Finset.Ico (stop n) H) b| ≤ 1/4 := by
  filter_upwards [Filter.eventually_ge_atTop 72] with n hn a d H hd
  obtain ⟨off,ho,hflat,he⟩ := flat_tail_all hn a d hd
  exact ⟨off,ho,hflat,he H⟩

end PM187

/-- Repeated labels on a finite collection of weighted coordinates produce just
one quadratic, with a coefficient-independent bound on its values. -/
theorem pm187OrbitSum (S : Finset ℕ) (W a d : ℕ → ℝ) (L T A : ℕ → ℕ)
    {k h j₀ : ℕ} (hh : 1 ≤ h) (hj₀ : j₀+h < k)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (hL : ∀ i ∈ S, 0 < L i)
    (hdvd : ∀ i ∈ S, h ∣ L i)
    (hA : ∀ i ∈ S, 3 ≤ A i)
    (hkT : ∀ i ∈ S, 4*k < T i)
    (hu : ∀ i ∈ S, pm187U (L i) (T i) (a i+((j₀+h:ℕ):ℝ)*d i) =
      pm187U (L i) (T i) (a i+(j₀:ℝ)*d i))
    (hv : ∀ i ∈ S, pm187V (A i) (T i) (pm187Y (L i) (a i+((j₀+h:ℕ):ℝ)*d i)) =
      pm187V (A i) (T i) (pm187Y (L i) (a i+(j₀:ℝ)*d i))) :
    ∃ c b p : ℝ, ∀ j < k,
      let z := c + b*(j:ℝ) + p*(j:ℝ)^2
      0 ≤ z ∧ z ≤ ∑ i ∈ S, W i ∧
      |z - ∑ i ∈ S, W i * (pm187Y (L i) (a i + (j:ℝ)*d i))^2| ≤
        ∑ i ∈ S, W i * (4*(k:ℝ)*(1/2^(A i))) := by
  classical
  let y := fun (i : ℕ) => pm187Y (L i) (a i)
  have step (i : ℕ) (hi : i ∈ S) := pm187OrbitCut hh hj₀ (hL i hi) (hdvd i hi)
    (hA i hi) (hkT i hi) (hu i hi) (hv i hi)
  choose! w _ hw using step
  refine ⟨∑ i ∈ S, W i * y i ^ 2, ∑ i ∈ S, W i * (2 * y i * w i),
    ∑ i ∈ S, W i * w i ^ 2, ?_⟩
  intro j hj z
  have he : z = ∑ i ∈ S, W i * (y i + (j:ℝ) * w i)^2 := by
    dsimp only [z]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hW i hi) (sq_nonneg _), ?_, ?_⟩
  · apply Finset.sum_le_sum
    intro i hi
    apply mul_le_of_le_one_right (hW i hi)
    have h : |y i + (j:ℝ) * w i| ≤ 1 := (hw i hi j hj).1
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [← mul_sub, abs_mul, abs_of_nonneg (hW i hi)]
    exact mul_le_mul_of_nonneg_left (hw i hi j hj).2 (hW i hi)

namespace PM187

theorem approx_phase (i a d j : ℕ) :
    phase i a + (j:ℝ) * phase i d = phase i (a+j*d) := by
  unfold phase
  push_cast
  ring

theorem approx_coord (i a : ℕ) : pm187Y (mult i) (phase i a) = coord i a := by
  have hm : (0:ℝ) < mult i := by exact_mod_cast mult_pos i
  have hb : (0:ℝ) < base i := by exact_mod_cast base_pos i
  have hh : (mult i:ℝ) * phase i a = (a:ℝ) / base i := by
    unfold phase period
    rw [Nat.cast_mul]
    field_simp
  unfold pm187Y coord
  rw [hh]

theorem approx_cut_le {n : ℕ} (hn : 0 < n) : cut n ≤ stop n :=
  le_trans (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4))
    ((Nat.pow_le_pow_left (Nat.le_succ n) 4).trans (Nat.le_add_right _ _))

theorem approx_mult_dvd {n h i : ℕ} (hn : 0 < n)
    (hh : 1 ≤ h) (hs : h ≤ small n) (hi : cut n ≤ i) : h ∣ mult i := by
  apply Nat.dvd_factorial hh
  refine hs.trans (le_trans ?_ (Nat.pow_le_pow_left hi _))
  unfold small cut
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hn (by decide)

theorem approx_mesh {n i : ℕ} (hlen : 4*len n < mesh (cut n))
    (hi : cut n ≤ i) : 4*len n < mesh i :=
  hlen.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)

theorem approx_errTerm {n i : ℕ} (hn : 0 < n)
    (hlen : 4*len n < mesh (cut n)) (hi : cut n ≤ i) :
    (wt i:ℝ) * (4*(len n:ℝ)*(1/2^(depth i))) ≤ (1/2:ℝ)^(i+4) := by
  have hp : 0 < i := (Nat.pow_pos (n := 3) hn).trans_le hi
  have hb : wt i * (4*len n) * 2^(i+4) ≤ 2^(depth i) := by
    refine le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left (wt i) (approx_mesh hlen hi).le)) ?_
    unfold wt depth mesh
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.le_self_pow (by decide : 9 ≠ 0) i
    omega
  rw [←mul_div_assoc,mul_one,←mul_div_assoc, one_div_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hb

theorem approx_err {n : ℕ} (hn : 0 < n)
    (hlen : 4*len n < mesh (cut n)) :
    (∑ i ∈ Finset.Ico (cut n) (stop n), (wt i:ℝ) * (4*(len n:ℝ)*(1/2^(depth i)))) ≤ 1/4 :=
  (Finset.sum_le_sum (fun _ hi => approx_errTerm hn hlen (Finset.mem_Ico.mp hi).1)).trans
    (flat_geom _ _)

/-- A short repetition certifies one common quadratic for all middle scales. -/
theorem approx_mid {n a d : ℕ} (hn : 0 < n) (hlen : 4*len n < mesh (cut n))
    (hshort : ¬ Long n a d) :
    ∃ c b p : ℝ, ∀ j < len n,
      let z := c + b*(j:ℝ) + p*(j:ℝ)^2
      0 ≤ z ∧ z ≤ ∑ i ∈ Finset.Ico (cut n) (stop n), (wt i:ℝ) ∧
      |z - energy (Finset.Ico (cut n) (stop n)) (a+j*d)| ≤ 1/4 := by
  simp only [Long, not_forall, ne_eq, not_not] at hshort
  obtain ⟨u,_,v,hv,huv,hsmall,heq⟩ := hshort
  let h := v-u
  have hh : 1 ≤ h := by unfold h; omega
  have hsum : u+h = v := Nat.add_sub_of_le huv.le
  let S := Finset.Ico (cut n) (stop n)
  have hi (i : ℕ) (hi : i ∈ S) : cut n ≤ i := (Finset.mem_Ico.mp hi).1
  have hA (i : ℕ) (hi' : i ∈ S) : 3 ≤ depth i := by
    have hi₀ : 0 < i := (Nat.pow_pos hn).trans_le (hi i hi')
    have : 0 < i^9 := Nat.pow_pos hi₀
    unfold depth
    omega
  have hg (i : ℕ) : glyph i (a+(u+h)*d) = glyph i (a+u*d) := by
    rw [hsum]
    exact (label_eq.mp heq i).symm
  have hu (i : ℕ) (_ : i ∈ S) :
      pm187U (mult i) (mesh i) (phase i a+((u+h:ℕ):ℝ)*phase i d) =
      pm187U (mult i) (mesh i) (phase i a+(u:ℝ)*phase i d) := by
    rw [approx_phase, approx_phase]
    exact congrArg Prod.fst (hg i)
  have hv' (i : ℕ) (_ : i ∈ S) :
      pm187V (depth i) (mesh i) (pm187Y (mult i) (phase i a+((u+h:ℕ):ℝ)*phase i d)) =
      pm187V (depth i) (mesh i) (pm187Y (mult i) (phase i a+(u:ℝ)*phase i d)) := by
    rw [approx_phase, approx_phase, approx_coord, approx_coord]
    exact congrArg Prod.snd (hg i)
  obtain ⟨c,b,p,hq⟩ := pm187OrbitSum S (fun i => (wt i:ℝ)) (fun i => phase i a)
    (fun i => phase i d) mult mesh depth hh (hsum.trans_lt hv)
    (fun i _ => Nat.cast_nonneg _) (fun i _ => mult_pos i)
    (fun i h' => approx_mult_dvd hn hh hsmall (hi i h')) hA
    (fun i h' => approx_mesh hlen (hi i h')) hu hv'
  refine ⟨c,b,p,fun j hj => ?_⟩
  obtain ⟨hz,hb,he⟩ := hq j hj
  simp only [approx_phase, approx_coord] at he
  exact ⟨hz,hb,he.trans (approx_err hn hlen)⟩

theorem approx_split {u v : ℕ} (huv : u ≤ v) (x : ℕ) :
    energy (Finset.range v) x =
      energy (Finset.range u) x + energy (Finset.Ico u v) x :=
  (Finset.sum_range_add_sum_Ico (fun i => (wt i:ℝ) * coord i x ^ 2) huv).symm

theorem approx_mass {n : ℕ} (hw : ∀ i < stop n, wt i ≤ wMax n) :
    (∑ i ∈ Finset.range (stop n), (wt i:ℝ)) ≤ ((stop n * wMax n:ℕ):ℝ) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (stop n), (wMax n:ℝ) :=
      Finset.sum_le_sum fun i hi => by exact_mod_cast hw i (Finset.mem_range.mp hi)
    _ = _ := by simp [nsmul_eq_mul]

theorem approx_interval {n : ℕ} (hn : 0 < n) (hw : ∀ i < stop n, wt i ≤ wMax n)
    {z : ℝ} (hz : 0 ≤ z) (hb : z ≤ ∑ i ∈ Finset.Ico (cut n) (stop n), (wt i:ℝ))
    (x : ℕ) :
    0 ≤ energy (Finset.range (cut n)) x + z ∧
    energy (Finset.range (cut n)) x + z ≤ ((stop n * wMax n:ℕ):ℝ) := by
  refine ⟨add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hz,
    le_trans ?_ (approx_mass hw)⟩
  rw [← Finset.sum_range_add_sum_Ico (fun i => (wt i:ℝ)) (approx_cut_le hn)]
  apply add_le_add _ hb
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) ((flat_coord_abs i x).trans (by norm_num))

theorem approx_round {x y u v : ℝ} (ht : |x-y| ≤ 1/4) (hp : |u-v| ≤ 1/4) :
    |u+x - ((⌊y⌋:ℝ)+v)| < 2 := by
  have h1 := abs_le.mp ht
  have h2 := abs_le.mp hp
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem approx_fits {n a d H : ℕ} (hH : stop n ≤ H)
    (ht : ∀ j < len n, |energy (Finset.Ico (stop n) H) (a+j*d) -
      energy (Finset.Ico (stop n) H) a| ≤ 1/4)
    (P : ℕ → ℝ) (hp : ∀ j < len n,
      |energy (Finset.range (stop n)) (a+j*d) - P j| ≤ 1/4) :
    Fits n H a d (fun j => (⌊energy (Finset.Ico (stop n) H) a⌋ : ℝ) + P j) := by
  generalize hm : stop n = m at hH ht hp ⊢
  intro j hj
  rw [approx_split hH]
  exact approx_round (ht j hj) (hp j hj)

/-- Use exact low and middle terms when there are no short returns; otherwise
replace the middle terms by a common quadratic using the short return. -/
theorem approx : ∀ᶠ n : ℕ in Filter.atTop, ∀ a d H : ℕ, stop n ≤ H →
    (∀ j < len n, |energy (Finset.Ico (stop n) H) (a+j*d) -
      energy (Finset.Ico (stop n) H) a| ≤ 1/4) →
    ∃ P : ℕ → ℝ, Fits n H a d P ∧ ((Long n a d ∧ Reg n a d P) ∨ Alt n a d P) := by
  filter_upwards [Filter.eventually_gt_atTop 0, len_mesh_lt, wt_le] with
    n hn hlen hw a d H hH ht
  let t := ⌊energy (Finset.Ico (stop n) H) a⌋
  by_cases h : Long n a d
  · let P := fun j => energy (Finset.range (stop n)) (a+j*d)
    refine ⟨fun j => (t:ℝ) + P j, approx_fits hH ht P ?_, Or.inl ⟨h,t,fun _ _ => rfl⟩⟩
    intro j _
    unfold P
    rw [sub_self, abs_zero]
    norm_num
  · obtain ⟨c,b,p,hq⟩ := approx_mid hn hlen h
    let P := fun j => energy (Finset.range (cut n)) (a+j*d) +
      (c + b*(j:ℝ) + p*(j:ℝ)^2)
    have hp (j : ℕ) (hj : j < len n) :
        |energy (Finset.range (stop n)) (a+j*d) - P j| ≤ 1/4 := by
      unfold P
      rw [approx_split (approx_cut_le hn), add_sub_add_left_eq_sub, abs_sub_comm]
      exact (hq j hj).2.2
    have hb (j : ℕ) (hj : j < len n) :
        0 ≤ P j ∧ P j ≤ ((stop n * wMax n:ℕ):ℝ) :=
      approx_interval hn hw (hq j hj).1 (hq j hj).2.1 _
    refine ⟨fun j => (t:ℝ) + P j, approx_fits hH ht P hp, Or.inr ⟨⟨(t:ℝ)+c,b,p,?_⟩,?_⟩⟩
    · intro j _
      unfold P
      ring
    · intro j hj k hk
      rw [add_sub_add_left_eq_sub]
      exact abs_le.mpr ⟨by linarith only [hb j hj,hb k hk],
        by linarith only [hb j hj,hb k hk]⟩

end PM187

namespace PM187Separation

/-- A sufficiently small real multiple of the unit lattice vanishes. -/
theorem int_lt_one_eq_zero (z : ℤ) (h : |(z : ℝ)| < 1) : (z : ℝ) = 0 := by
  have hz : |z| < 1 := by exact_mod_cast h
  have he : z = 0 := by
    have hpair := abs_lt.mp hz
    omega
  simp [he]

/-- The three representatives of an affine orbit modulo one are collinear when
they fall in a common cell of width less than 1/(2k). -/
theorem close_affine {u v w k : ℕ} (huv : u < v) (hvw : v < w) (hwk : w ≤ k)
    {x y z a b : ℝ} {r s t : ℤ}
    (hx : x = a + (u : ℝ) * b + r) (hy : y = a + (v : ℝ) * b + s)
    (hz : z = a + (w : ℝ) * b + t)
    (hxy : |y - x| < 1 / (2 * (k : ℝ)))
    (hxz : |z - x| < 1 / (2 * (k : ℝ))) :
    ((w : ℝ) - v) * x + ((v : ℝ) - u) * z =
      (((v : ℝ) - u) + ((w : ℝ) - v)) * y := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hu : (u : ℝ) < v := by exact_mod_cast huv
  have hv : (v : ℝ) < w := by exact_mod_cast hvw
  have hw : (w : ℝ) ≤ k := by exact_mod_cast hwk
  have h0 : 0 ≤ (u : ℝ) := Nat.cast_nonneg _
  have half (m e : ℝ) (hm : 0 ≤ m) (hle : m ≤ k)
      (he : |e| < 1 / (2 * (k : ℝ))) : |m * e| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hm]
    have hke := (lt_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mp he
    have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg e)
    linarith
  let n : ℤ := ((w : ℤ) - u) * (s - r) - ((v : ℤ) - u) * (t - r)
  have hid : (n : ℝ) = ((w : ℝ) - u) * (y - x) - ((v : ℝ) - u) * (z - x) := by
    dsimp [n]
    rw [hx, hy, hz]
    push_cast
    ring
  have hsmall : |(n : ℝ)| < 1 := by
    rw [hid]
    refine (abs_sub _ _).trans_lt ?_
    have h1 := half ((w : ℝ) - u) (y-x) (by linarith) (by linarith) hxy
    have h2 := half ((v : ℝ) - u) (z-x) (by linarith) (by linarith) hxz
    linarith
  linarith only [hid, int_lt_one_eq_zero n hsmall]

/-- Convexity identity with unnormalized barycentric weights. -/
theorem gap_sq (p r x y z : ℝ) (ha : r*x + p*z = (p+r)*y) :
    r*x^2 + p*z^2 - (p+r)*y^2 = r*(x-y)^2 + p*(z-y)^2 := by
  linear_combination 2 * y * ha

/-- If one coordinate has enough curvature, the weighted sum of squared
coordinates, even with bounded additive noise, cannot stay in one interval. -/
theorem weighted_gap {ι : Type*} (S : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ S)
    (W X Y Z : ι → ℝ) (M p r σ e₁ e₂ e₃ B L : ℝ)
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (ha : ∀ i ∈ S, r * X i + p * Z i = (p + r) * Y i)
    (hs : Z i₀ - X i₀ = (p + r) * σ)
    (hdom : L + M < W i₀ * σ ^ 2)
    (he₁ : 0 ≤ e₁) (he₂ : e₂ ≤ M) (he₃ : 0 ≤ e₃)
    (hX : e₁ + ∑ i ∈ S, W i * (X i)^2 ≤ B + L)
    (hY : B ≤ e₂ + ∑ i ∈ S, W i * (Y i)^2)
    (hZ : e₃ + ∑ i ∈ S, W i * (Z i)^2 ≤ B + L) : False := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have ht : 0 < p + r := by positivity
  have hyx : Y i₀ - X i₀ = p * σ := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination p * hs - ha i₀ hi₀
  have hzy : Z i₀ - Y i₀ = r * σ := by linarith only [hs, hyx]
  let g := fun i => W i * (r * (X i - Y i)^2 + p * (Z i - Y i)^2)
  have hg : ∀ i ∈ S, 0 ≤ g i := by
    intro i hi
    exact mul_nonneg (hW i hi) (by positivity)
  have hmain : (p+r)*(L+M) < g i₀ := by
    have hpr : 1 ≤ p*r := one_le_mul_of_one_le_of_one_le hp hr
    have h₀ : 0 ≤ W i₀ := hW i₀ hi₀
    calc
      _ < (p+r)*(W i₀*σ^2) := mul_lt_mul_of_pos_left hdom ht
      _ ≤ (p+r)*(W i₀*σ^2)*(p*r) := le_mul_of_one_le_right (by positivity) hpr
      _ = g i₀ := by
        dsimp [g]
        rw [show X i₀ - Y i₀ = -(p * σ) by linarith only [hyx], hzy]
        ring
  have hgt := hmain.trans_le (Finset.single_le_sum hg hi₀)
  have heq : ∑ i ∈ S, g i = r * (∑ i ∈ S, W i * (X i)^2) +
      p * (∑ i ∈ S, W i * (Z i)^2) - (p+r) * (∑ i ∈ S, W i * (Y i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [g]
    rw [← gap_sq p r _ _ _ (ha i hi)]
    ring
  rw [heq] at hgt
  have hx : r*(∑ i ∈ S, W i*(X i)^2) ≤ r*(B+L) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have hz : p*(∑ i ∈ S, W i*(Z i)^2) ≤ p*(B+L) :=
    mul_le_mul_of_nonneg_left (by linarith) hp0.le
  have hy : (p+r)*(B-M) ≤ (p+r)*(∑ i ∈ S, W i*(Y i)^2) :=
    mul_le_mul_of_nonneg_left (by linarith) ht.le
  linarith only [hx, hy, hz, hgt]

/-- Truncated version of the norm, allowing bounded low-coordinate noise. -/
def value {ι : Type*} (S : Finset ι) (W : ι → ℝ) (y : ι → ℕ → ℝ) (e : ℕ → ℝ)
    (j : ℕ) : ℝ := e j + ∑ i ∈ S, W i * (y i j)^2

/-- A triple cannot share one approximate key. The band and cell assumptions
are imposed only at the three positions, never throughout the progression. -/
theorem separation {ι : Type*} (S : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ S)
    (W : ι → ℝ) (y : ι → ℕ → ℝ) (e : ℕ → ℝ)
    (M σ : ℝ) (B : ℤ) {u v w k : ℕ} (huv : u < v) (hvw : v < w) (hwk : w ≤ k)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (horbit : ∀ i ∈ S, ∃ a b : ℝ, ∀ j : ℕ, ∃ z : ℤ, y i j = a + j * b + z)
    (hcell : ∀ i ∈ S, |y i v - y i u| < 1 / (2 * (k : ℝ)) ∧
      |y i w - y i u| < 1 / (2 * (k : ℝ)))
    (hs : y i₀ w - y i₀ u = ((w : ℝ) - u) * σ)
    (hdom : 9 + M < W i₀ * σ ^ 2)
    (he : ∀ j ≤ k, 0 ≤ e j ∧ e j ≤ M)
    (hu : value S W y e u < B + (5 : ℝ))
    (hv : (B : ℝ) - 4 < value S W y e v)
    (hw : value S W y e w < B + (5 : ℝ)) : False := by
  have hp : 1 ≤ (v : ℝ) - u := by
    have hp' : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
    linarith
  have hr : 1 ≤ (w : ℝ) - v := by
    have hr' : (v : ℝ) + 1 ≤ w := by exact_mod_cast hvw
    linarith
  refine weighted_gap S i₀ hi₀ W (fun i => y i u) (fun i => y i v) (fun i => y i w)
    M _ _ σ (e u) (e v) (e w) ((B : ℝ)-4) 9 hp hr hW ?_ ?_ hdom
    (he u (by omega)).1 (he v (by omega)).2 (he w hwk).1 ?_ hv.le ?_
  · intro i hi
    obtain ⟨a,b,h⟩ := horbit i hi
    obtain ⟨r,hx⟩ := h u
    obtain ⟨s,hy⟩ := h v
    obtain ⟨t,hz⟩ := h w
    exact close_affine huv hvw hwk hx hy hz (hcell i hi).1 (hcell i hi).2
  · rw [hs]
    ring
  · change value S W y e u ≤ _
    linarith
  · change value S W y e w ≤ _
    linarith

/-- A candidate within two integer bands and with approximant error below two
forces the actual norm into a common interval of length nine. -/
theorem near_band (F P : ℝ) (B : ℤ) (herr : |F - P| < 2) (hB : |⌊P⌋ - B| ≤ 2) :
    (B : ℝ) - 4 < F ∧ F < (B : ℝ) + 5 := by
  have habs := abs_lt.mp herr
  have h1 : (B : ℝ) - 2 ≤ (⌊P⌋ : ℝ) := by
    have hh := abs_le.mp hB
    exact_mod_cast (show B - 2 ≤ ⌊P⌋ by omega)
  have h2 : (⌊P⌋ : ℝ) ≤ (B : ℝ) + 2 := by
    have hh := abs_le.mp hB
    exact_mod_cast (show ⌊P⌋ ≤ B + 2 by omega)
  constructor <;> linarith [Int.floor_le P, Int.lt_floor_add_one P]


/-- The selected coordinate does not wrap between two points in the cell
when the total angular motion is less than half a turn. -/
theorem same_slope {u w k : ℕ} (huw : u < w) (hwk : w ≤ k)
    (x z a σ : ℝ) (r t : ℤ) (hx : x = a + (u : ℝ) * σ + r)
    (hz : z = a + (w : ℝ) * σ + t)
    (hcell : |z - x| < 1 / (2 * (k : ℝ))) (hσ : (k : ℝ) * |σ| < 1 / 2) :
    z - x = ((w : ℝ) - u) * σ := by
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hwu : (u : ℝ) ≤ w := by exact_mod_cast huw.le
  have hw : (w : ℝ) ≤ k := by exact_mod_cast hwk
  have h1 : |z - x| < 1 / 2 := by
    refine hcell.trans_le ?_
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : |((w : ℝ) - u) * σ| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hwu)]
    exact (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) u] :
      (w : ℝ) - u ≤ k) (abs_nonneg σ)).trans_lt hσ
  have h3 : ((t-r : ℤ) : ℝ) = (z-x) - ((w : ℝ) - u) * σ := by
    rw [hx, hz]
    push_cast
    ring
  have h4 : |((t-r : ℤ) : ℝ)| < 1 := by
    rw [h3]
    exact (abs_sub _ _).trans_lt (by linarith)
  linarith only [h3, int_lt_one_eq_zero _ h4]

/-- Positions at which a given key is one of the five candidates. -/
theorem card_le_two {ι : Type*} (S : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ S)
    (W : ι → ℝ) (y : ι → ℕ → ℝ) (e P : ℕ → ℝ)
    (M σ : ℝ) (B : ℤ) (k : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j ≤ k)
    (hW : ∀ i ∈ S, 0 ≤ W i)
    (horbit : ∀ i ∈ S, ∃ a b : ℝ, ∀ j : ℕ, ∃ z : ℤ, y i j = a + j * b + z)
    (hcell : ∀ i ∈ S, ∀ u ∈ J, ∀ v ∈ J, |y i v - y i u| < 1 / (2 * (k : ℝ)))
    (hmain : ∃ a : ℝ, ∀ j : ℕ, ∃ z : ℤ, y i₀ j = a + j * σ + z)
    (hσ : (k : ℝ) * |σ| < 1 / 2)
    (hdom : 9 + M < W i₀ * σ ^ 2)
    (he : ∀ j ≤ k, 0 ≤ e j ∧ e j ≤ M)
    (herr : ∀ j ∈ J, |value S W y e j - P j| < 2)
    (hB : ∀ j ∈ J, |⌊P j⌋ - B| ≤ 2) : J.card ≤ 2 := by
  obtain ⟨a,hm⟩ := hmain
  have hno (u v w : ℕ) (hu : u ∈ J) (hv : v ∈ J) (hw : w ∈ J)
      (huv : u < v) (hvw : v < w) : False := by
    obtain ⟨r,hx⟩ := hm u
    obtain ⟨t,hz⟩ := hm w
    have hs := same_slope (huv.trans hvw) (hJ w hw) _ _ _ _ _ _ hx hz
      (hcell i₀ hi₀ u hu w hw) hσ
    exact separation S i₀ hi₀ W y e M σ B huv hvw (hJ w hw) hW horbit
      (fun i hi => ⟨hcell i hi u hu v hv, hcell i hi u hu w hw⟩) hs hdom he
      (near_band _ _ _ (herr u hu) (hB u hu)).2
      (near_band _ _ _ (herr v hv) (hB v hv)).1
      (near_band _ _ _ (herr w hw) (hB w hw)).2
  by_contra! hc
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp hc
  rcases lt_or_gt_of_ne huv with huv | hvu
  · rcases lt_or_gt_of_ne hvw with hvw | hwv
    · exact hno u v w hu hv hw huv hvw
    · rcases lt_or_gt_of_ne huw with huw | hwu
      · exact hno u w v hu hw hv huw hwv
      · exact hno w u v hw hu hv hwu huv
  · rcases lt_or_gt_of_ne huw with huw | hwu
    · exact hno v u w hv hu hw hvu huw
    · rcases lt_or_gt_of_ne hvw with hvw | hwv
      · exact hno v w u hv hw hu hvw hwu
      · exact hno w v u hw hv hu hwv hvu

end PM187Separation

namespace PM187

theorem shape_coord_range (i a : ℕ) : -1/2 ≤ coord i a ∧ coord i a < 1/2 := by
  unfold coord
  constructor <;> linarith [Int.fract_nonneg ((a:ℝ) / base i),
    Int.fract_lt_one ((a:ℝ) / base i)]

theorem shape_energy_bound (S : Finset ℕ) (a : ℕ) :
    0 ≤ energy S a ∧ energy S a ≤ ∑ i ∈ S, (wt i:ℝ) := by
  unfold energy
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
    Finset.sum_le_sum ?_⟩
  intro i _
  have h := shape_coord_range i a
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.le)]

theorem shape_orbit (i a d : ℕ) :
    ∃ x : ℝ, ∀ j : ℕ, ∃ z : ℤ, coord i (a+j*d) = x + j * ((d:ℝ) / base i) + z := by
  refine ⟨(a:ℝ) / base i - 1/2, fun j => ⟨-⌊((a+j*d:ℕ):ℝ) / base i⌋,?_⟩⟩
  unfold coord Int.fract
  push_cast
  ring

theorem shape_narrow {n i a b : ℕ} (hlen : 0 < len n)
    (ht : 4 * len n < mesh (cut n)) (hi : cut n ≤ i)
    (hab : label a = label b) : |coord i a - coord i b| < 1 / (2 * (len n:ℝ)) := by
  have hh : 4 * len n < mesh i := ht.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have hM : 0 < (mesh i:ℝ) := by exact_mod_cast mesh_pos _
  have hT : 4 * (len n:ℝ) < mesh i := by exact_mod_cast hh
  have hdepth : i ≤ depth i := (Nat.le_self_pow (by decide : 9 ≠ 0) i).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 16384))
  have hpow : (mesh i:ℝ) ≤ 2^depth i := by
    unfold mesh
    push_cast
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hdepth
  have hV : pm187V (depth i) (mesh i) (coord i a) =
      pm187V (depth i) (mesh i) (coord i b) :=
    congrArg Prod.snd (label_eq.mp hab i)
  calc
    _ ≤ 1/2^depth i + (1/2-|coord i a|)/mesh i :=
      pm187V_width (mesh_pos i) (shape_coord_range _ _) (shape_coord_range _ _) hV
    _ ≤ 1/(mesh i:ℝ) + 1/(mesh i:ℝ) :=
      by exact add_le_add (one_div_le_one_div_of_le hM hpow)
                 (div_le_div_of_nonneg_right (by linarith [abs_nonneg (coord i a)]) hM.le)
    _ < _ := by
      rw [← add_div]
      exact (div_lt_div_iff₀ hM (by positivity)).mpr (by linarith only [hT])

theorem shape_degree {n a d H : ℕ} (P : ℕ → ℝ) (l : ℕ) (B : ℤ) (J : Finset ℕ)
    (hlen : 0 < len n) (ht : 4 * len n < mesh (cut n))
    (hP : Fits n H a d P)
    (hJ : ∀ j ∈ J, j < len n ∧ label (a+j*d) = l ∧ |⌊P j⌋-B| ≤ 2)
    (i₀ : ℕ) (hi₀ : cut n ≤ i₀) (hH : i₀ < H)
    (hst : (len n : ℝ) * |(d : ℝ) / base i₀| < 1/2)
    (hwt : 9 + (∑ j ∈ Finset.range (cut n), (wt j:ℝ)) <
      (wt i₀:ℝ) * ((d:ℝ) / base i₀)^2) :
    J.card ≤ 2 := by
  let S := Finset.range H \ Finset.range (cut n)
  have hi : i₀ ∈ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_range.mpr hH, fun h => hi₀.not_gt (Finset.mem_range.mp h)⟩
  let W := fun i => (wt i:ℝ)
  let y := fun i j => coord i (a+j*d)
  let e := fun j => energy (Finset.range (cut n)) (a+j*d)
  have split (j : ℕ) : PM187Separation.value S W y e j = energy (Finset.range H) (a+j*d) := by
    unfold PM187Separation.value
    rw [add_comm]
    exact Finset.sum_sdiff (f := fun i => (wt i:ℝ) * coord i (a+j*d) ^ 2)
      (Finset.range_mono (hi₀.trans hH.le))
  refine PM187Separation.card_le_two S i₀ hi W y e P _ _ B (len n) J
    (fun j hj => (hJ j hj).1.le) (fun _ _ => Nat.cast_nonneg _) ?_ ?_
    (shape_orbit i₀ a d) hst hwt (fun j _ => shape_energy_bound _ (a+j*d)) ?_
    (fun j hj => (hJ j hj).2.2)
  · intro i _
    obtain ⟨x,hx⟩ := shape_orbit i a d
    exact ⟨x, (d:ℝ) / base i, hx⟩
  · intro i hi' u hu v hv
    have hcut : cut n ≤ i := le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hi').2 (Finset.mem_range.mpr h)
    exact shape_narrow hlen ht hcut ((hJ v hv).2.1.trans (hJ u hu).2.1.symm)
  · intro j hj
    rw [split]
    exact hP j (hJ j hj).1

theorem shape_keys (l : ℕ) (b : ℤ) :
    (keysAt l b).Nonempty ∧ (keysAt l b).card ≤ 5 := by
  refine ⟨⟨keyOf l b, keysAt_mem.mpr ⟨b,by simp,rfl⟩⟩, ?_⟩
  unfold keysAt
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem trace_shape : ∀ᶠ n : ℕ in Filter.atTop, ∀ a d H : ℕ,
    start n ≤ d → d < start (n+1) → stop n ≤ H → ∀ P : ℕ → ℝ,
      Fits n H a d P → Shape (sig n a d P) := by
  filter_upwards [Filter.eventually_gt_atTop 0, dominating, len_mesh_lt] with n hn hd ht
  intro a d H h1 h2 h3 P hP
  obtain ⟨i₀,hi₀,hi₁,hst,hwt⟩ := hd d h1 h2
  have hlen := len_pos hn
  refine ⟨Finset.card_pos.mp ((sig_card _ _ _ P).symm ▸ hlen),?_,?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := sig_mem.mp hp
    exact shape_keys _ _
  intro v
  let U := (sig n a d P).filter fun p => v ∈ p.2.2
  change U.card ≤ 2
  rcases U.eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  have hv : v ∈ (sig n a d P).biUnion (fun p => p.2.2) :=
    Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mp hp⟩
  obtain ⟨j₀,_,B,_,hB⟩ := sig_anchor hv
  let l := label (a+j₀*d)
  let J := (Finset.range (len n)).filter (fun j => label (a+j*d) = l ∧ |⌊P j⌋-B| ≤ 2)
  have hc : J.card ≤ 2 := shape_degree P l B J hlen ht hP
    (fun _ hj => ⟨Finset.mem_range.mp (Finset.mem_filter.mp hj).1,
      (Finset.mem_filter.mp hj).2⟩) i₀ hi₀ (hi₁.trans_le h3) hst hwt
  let point := fun j => (j,label (a+j*d),keysAt (label (a+j*d)) ⌊P j⌋)
  have hsub : U ⊆ J.image point := by
    intro p' hp'
    obtain ⟨hp₀,hv'⟩ := Finset.mem_filter.mp hp'
    obtain ⟨j,hj,rfl⟩ := sig_mem.mp hp₀
    obtain ⟨z,hz,hkey⟩ := keysAt_mem.mp hv'
    obtain ⟨hl,rfl⟩ := keyOf_inj (hB.trans hkey.symm)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj,hl.symm,hz⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hc)

end PM187

namespace PM187

noncomputable def spanLen (d : ℕ) := ⌊(1 - (1/2:ℝ)) * Real.log (d:ℝ) / Real.log 2⌋₊ + 1

def Covered (H a d : ℕ) (U : Trace) : Prop :=
  ∀ p ∈ U, ∃ i < spanLen d, key H (a+i*d) ∈ p.2.2 ∧ label (a+i*d) = p.2.1

def RegularTrace (n : ℕ) (U : Trace) : Prop :=
  ∃ a d : ℕ, ∃ P : ℕ → ℝ, U = sig n a d P ∧ TailFlat n a d ∧
    Long n a d ∧ Reg n a d P ∧ d < start (n+1)

def OtherTrace (n : ℕ) (U : Trace) : Prop :=
  ∃ a d : ℕ, ∃ P : ℕ → ℝ, U = sig n a d P ∧ TailFlat n a d ∧ Alt n a d P

theorem close_band {x y : ℝ} (h : |x - y| < 2) :
    |⌊y⌋ - ⌊x⌋| ≤ 2 := by
  have h₁ : ⌊y⌋ - 2 ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [(abs_lt.mp h).1,Int.floor_le y]
  have h₂ : ⌊x⌋ - 2 ≤ ⌊y⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [(abs_lt.mp h).2,Int.floor_le x]
  rw [abs_le]
  omega

theorem covers_fitted {n H a d off : ℕ} (P : ℕ → ℝ)
    (ho : off ≤ len n) (hm : 2 * len n ≤ spanLen d)
    (hf : Fits n H (a+off*d) d P) :
    Covered H a d (sig n (a+off*d) d P) := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := sig_mem.mp hp
  refine ⟨off+j,by omega,?_⟩
  rw [Nat.add_mul,← Nat.add_assoc]
  exact ⟨keysAt_mem.mpr ⟨_,close_band (hf j hj),rfl⟩,rfl⟩

theorem select_trace :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a d H : ℕ, start n ≤ d → d < start (n+1) →
      stop n ≤ H → ∃ U : Trace, (Shape U ∧ U.card = len n) ∧
        (RegularTrace n U ∨ OtherTrace n U) ∧ Covered H a d U := by
  filter_upwards [flat_tail, approx, trace_shape, start_len_le] with n ht hp hs hm
  intro a d H hlo hhi hH
  obtain ⟨off,ho,hflat,herr⟩ := ht a d H hhi
  obtain ⟨P,hfit,hcase⟩ := hp (a+off*d) d H hH herr
  refine ⟨sig n (a+off*d) d P,
    ⟨hs _ _ _ hlo hhi hH P hfit,sig_card _ _ _ _⟩,?_,covers_fitted P ho (hm d hlo) hfit⟩
  rcases hcase with ⟨hL,hR⟩|hA
  · exact Or.inl ⟨_,_,_,rfl,hflat,hL,hR,hhi⟩
  · exact Or.inr ⟨_,_,_,rfl,hflat,hA⟩

theorem trace_families :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ N : ℕ, n ≤ N →
    ∃ R A : Finset Trace,
      (∀ U ∈ R ∪ A, Shape U ∧ U.card = len n) ∧
      (∀ U ∈ R, RegularTrace n U) ∧ (∀ U ∈ A, OtherTrace n U) ∧
      ∀ a d : ℕ, a ≤ N → d ≤ N → start n ≤ d → d < start (n+1) →
        ∃ U ∈ R ∪ A, Covered (stop N) a d U := by
  classical
  filter_upwards [select_trace] with n ht
  intro N hn
  have hstop : stop n ≤ stop N :=
    Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 4) _
  let I := ((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter
    (fun t => start n ≤ t.2 ∧ t.2 < start (n+1))
  have choice (t : ℕ × ℕ) (h : t ∈ I) :=
    ht t.1 t.2 (stop N) (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2 hstop
  choose! F hF using choice
  let T := I.image F
  let R := T.filter (RegularTrace n)
  let A := T.filter (OtherTrace n)
  have he : R ∪ A = T := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    intro U h
    obtain ⟨t,hi,rfl⟩ := Finset.mem_image.mp h
    have hm : F t ∈ T := Finset.mem_image_of_mem F hi
    rcases (hF t hi).2.1 with h|h
    · exact Finset.mem_union_left A (Finset.mem_filter.mpr ⟨hm,h⟩)
    · exact Finset.mem_union_right R (Finset.mem_filter.mpr ⟨hm,h⟩)
  refine ⟨R,A,?_,fun _ h => (Finset.mem_filter.mp h).2,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  · rw [he]
    intro U h
    obtain ⟨t,hi,rfl⟩ := Finset.mem_image.mp h
    exact (hF t hi).1
  · intro a d ha hd hlo hhi
    rw [he]
    have hi : (a,d) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),Finset.mem_range.mpr (Nat.lt_succ_of_le hd)⟩,
      hlo,hhi⟩
    exact ⟨F (a,d),Finset.mem_image_of_mem F hi,(hF _ hi).2.2⟩

end PM187


theorem main_result : let len (n : ℕ) : ℕ := 36*n^40
let small (n : ℕ) : ℕ := n^10
let cut (n : ℕ) : ℕ := n^3
let stop (n : ℕ) : ℕ := (n+1)^4 + 256
let base (i : ℕ) : ℕ := 2^(144*i^10)
let start (n : ℕ) : ℕ := base (n^4)
let mult (i : ℕ) : ℕ := Nat.factorial (i^4)
let mesh (i : ℕ) : ℕ := 2^i
let depth (i : ℕ) : ℕ := 16384*i^9
let wt (i : ℕ) : ℕ := 2^(8192*i^9)
let period (i : ℕ) : ℕ := mult i * base i
let phase (i a : ℕ) : ℝ := (a:ℝ) / period i
let coord (i a : ℕ) : ℝ := Int.fract ((a:ℝ) / base i) - 1/2
let energy (I : Finset ℕ) (a : ℕ) : ℝ :=
  ∑ i ∈ I, (wt i:ℝ) * coord i a ^ 2
let pm187Threshold (A T : ℕ)
    (i : Fin (A+1) × Fin (2*T+1) × Bool) : ℝ :=
  let v := (i.2.1.val : ℝ) / (2^i.1.val * T)
  if i.2.2 then v else 1 - v
let pm187V (A T : ℕ) (y : ℝ) :
    Fin (A+1) × Fin (2*T+1) × Bool → Bool :=
  fun i => decide (pm187Threshold A T i ≤ y + 1/2)
let pm187U (L T : ℕ) (z : ℝ) : ℤ :=
  ⌊((L*T:ℕ):ℝ) * Int.fract z⌋
let Test (i : ℕ) := Fin (depth i+1) × Fin (2*mesh i+1) × Bool
let Glyph (i : ℕ) := ℤ × (Test i → Bool)
let glyph (i a : ℕ) : Glyph i :=
  (pm187U (mult i) (mesh i) (phase i a), pm187V (depth i) (mesh i) (coord i a))
let profile (a : ℕ) := fun i : ℕ => glyph i a
let label (a : ℕ) := Function.invFun profile (profile a)
let TailFlat (n a d : ℕ) : Prop :=
  ∀ i ≥ stop n, ∀ j < len n, glyph i (a+j*d) = glyph i a
let keyOf (l : ℕ) (b : ℤ) : ℕ := Encodable.encode (l,b)
let key (H a : ℕ) := keyOf (label a) ⌊energy (Finset.range H) a⌋
let wMax (n : ℕ) : ℕ := 2^(5000000*n^36)
let Point := ℕ × ℕ × Finset ℕ
let Trace := Finset Point
let keysAt (l : ℕ) (b : ℤ) : Finset ℕ :=
  (Finset.Icc (b-2) (b+2)).image (keyOf l)
let form {m : ℕ} (L : Fin m → ℕ) (V : Fin m → ℤ) : Trace :=
  Finset.univ.image fun j => (j.val,L j,keysAt (L j) (V j))
let word (n a d : ℕ) : Fin (len n) → ℕ := fun j => label (a+j.val*d)
let sig (n a d : ℕ) (P : ℕ → ℝ) : Trace :=
  form (word n a d) (fun j => ⌊P j.val⌋)
let Shape (U : Trace) : Prop :=
  U.Nonempty ∧ (∀ p ∈ U, p.2.2.Nonempty ∧ p.2.2.card ≤ 5) ∧
  ∀ v : ℕ, (U.filter (fun p => v ∈ p.2.2)).card ≤ 2
let Long (n a d : ℕ) : Prop :=
  ∀ i < len n, ∀ j < len n, i < j → j-i ≤ small n → label (a+i*d) ≠ label (a+j*d)
let Reg (n a d : ℕ) (P : ℕ → ℝ) : Prop :=
  ∃ t : ℤ, ∀ j < len n, P j = (t:ℝ) + energy (Finset.range (stop n)) (a+j*d)
let Alt (n a d : ℕ) (P : ℕ → ℝ) : Prop :=
  (∃ c b p : ℝ, ∀ j < len n,
    P j = energy (Finset.range (cut n)) (a+j*d) + c + b*(j:ℝ) + p*(j:ℝ)^2) ∧
  (∀ j < len n, ∀ k < len n, |P j - P k| ≤ ((stop n * wMax n : ℕ):ℝ))
let spanLen (d : ℕ) := ⌊(1 - (1/2:ℝ)) * Real.log (d:ℝ) / Real.log 2⌋₊ + 1
let Covered (H a d : ℕ) (U : Trace) : Prop :=
  ∀ p ∈ U, ∃ i < spanLen d, key H (a+i*d) ∈ p.2.2 ∧ label (a+i*d) = p.2.1
let RegularTrace (n : ℕ) (U : Trace) : Prop :=
  ∃ a d : ℕ, ∃ P : ℕ → ℝ, U = sig n a d P ∧ TailFlat n a d ∧
    Long n a d ∧ Reg n a d P ∧ d < start (n+1)
let OtherTrace (n : ℕ) (U : Trace) : Prop :=
  ∃ a d : ℕ, ∃ P : ℕ → ℝ, U = sig n a d P ∧ TailFlat n a d ∧ Alt n a d P
∀ᶠ n : ℕ in Filter.atTop, ∀ N : ℕ, n ≤ N →
∃ R A : Finset Trace,
  (∀ U ∈ R ∪ A, Shape U ∧ U.card = len n) ∧
  (∀ U ∈ R, RegularTrace n U) ∧ (∀ U ∈ A, OtherTrace n U) ∧
  ∀ a d : ℕ, a ≤ N → d ≤ N → start n ≤ d → d < start (n+1) →
    ∃ U ∈ R ∪ A, Covered (stop N) a d U :=
by
  exact PM187.trace_families

#print axioms main_result
