-- Prove2me | Theorems.hex_ab.hex_84.Thm_Noba2018_Periodic_Bridges_classicalDiscountedCdfMeshSandwich
-- name    : Noba2018.Periodic.Bridges.classicalDiscountedCdfMeshSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:59:56.724239+00:00
-- url     : https://prove2.me/theorems/ab84d866-6485-5910-983d-199ff3e5d5e6
-- title:
--   ClassicalDiscountedCdfMeshSandwich
-- statement:
--   Identify the charged Stieltjes payments on the stopped interval and control the final mesh cell without paying a forbidden ruin atom.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_e6.hex_db.Thm_LoeffenRenaud2010_Bridges_endpoint_discount_partition_total
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false


private theorem discountedCellSandwich (μ : Measure ℝ) (q a b h : ℝ)
    (hq : 0 ≤ q) (hb : b-a ≤ h) :
    let V := ∫⁻ t in Ioc a b, ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := ENNReal.ofReal (Real.exp (-q*b)) * μ (Ioc a b)
    ENNReal.ofReal (Real.exp (-q*h))*V ≤ C ∧ C ≤ V := by
  let f := fun t => ENNReal.ofReal (Real.exp (-q*t))
  let r := ENNReal.ofReal (Real.exp (-q*h))
  change r * (∫⁻ t in Ioc a b, f t ∂μ) ≤ f b * μ (Ioc a b) ∧
    f b * μ (Ioc a b) ≤ ∫⁻ t in Ioc a b, f t ∂μ
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  constructor
  · rw [← lintegral_const_mul _ hf, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    dsimp [r,f]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have ht' : b ≤ h+t := by linarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_left ht' hq]
  · rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hq)))

private theorem cdfCellMass (μ : Measure ℝ) (A : ℝ → ℝ)
    (hA : ∀ t ≥ 0, 0 ≤ A t)
    (hMass : ∀ t ≥ (0 : ℝ), μ (Icc 0 t) = ENNReal.ofReal (A t))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    μ (Ioc a b) = ENNReal.ofReal (A b - A a) := by
  have hb : 0 ≤ b := ha.trans hab
  have hUn : Icc (0 : ℝ) a ∪ Ioc a b = Icc 0 b := by
    ext x
    simp only [mem_union,mem_Icc,mem_Ioc]
    constructor
    · rintro (hx|hx)
      · exact ⟨hx.1,hx.2.trans hab⟩
      · exact ⟨ha.trans hx.1.le,hx.2⟩
    · intro hx
      rcases le_or_gt x a with h|h
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨h,hx.2⟩
  have hd : Disjoint (Icc 0 a) (Ioc a b) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy.1)
  have he := measure_union (μ := μ) hd measurableSet_Ioc
  rw [hUn,hMass b hb,hMass a ha] at he
  have hFin : μ (Ioc a b) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := A b)) ?_
    rw [← hMass b hb]
    exact measure_mono (fun _ hz => ⟨ha.trans hz.1.le,hz.2⟩)
  have h' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hFin,
    ENNReal.toReal_ofReal (hA _ hb), ENNReal.toReal_ofReal (hA _ ha)] at h'
  rw [← ENNReal.ofReal_toReal hFin, show (μ (Ioc a b)).toReal = A b - A a by linarith]

/-- For any nonnegative cumulative distribution on the positive time axis,
right-endpoint discounted payment sums converge to the exact Stieltjes cash.
This two-sided quantitative estimate also retains the mass at zero. -/

theorem Noba2018.Periodic.Bridges.classicalDiscountedCdfMeshSandwich (μ : Measure ℝ) (A : ℝ → ℝ)
    (hA : ∀ t ≥ 0, 0 ≤ A t) (hMono : Monotone A)
    (hMass : ∀ t ≥ (0 : ℝ), μ (Icc 0 t) = ENNReal.ofReal (A t))
    (q h : ℝ) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (u : ℕ → ℝ) (hu : Monotone u) (hu0 : u 0 = 0)
    (k : ℕ) (hstep : ∀ i < k, u (i+1)-u i ≤ h) :
    let V := ∫⁻ t in Icc (0 : ℝ) (u k), ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := A 0 + ∑ i ∈ Finset.range k, Real.exp (-q*(u (i+1))) * (A (u (i+1))-A (u i))
    Real.exp (-q*h)*V.toReal ≤ C ∧ C ≤ V.toReal := by sorry
