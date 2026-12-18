-- Prove2me | Theorems.hex_a2.hex_14.Thm_ShapleyFair_randomization_remark
-- name    : ShapleyFair.randomization_remark
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:23.333494+00:00
-- url     : https://prove2.me/theorems/a2146e3f-ab98-5960-b527-ef8d85418f3f
-- title:
--   Section 3.3 remark — randomization cannot improve the ex-ante ratio
-- statement:
--   For any probability law supported on feasible allocations of a concave instance, the Bochner mean allocation is feasible and gives every agent at least its expected utility; equality holds for linear valuations. Hence any ex-ante $\alpha$-SVF guarantee is attained by the deterministic mean allocation.
--
--   Differences from the source:
--   - encoding: expectations of allocations and utilities are written without analytic side conditions → the identity allocation and every utility random variable are Bochner integrable; reason: Lean's Bochner integral is zero on non-integrable functions, while the source's compact feasible support makes these integrability conditions automatic.
-- source:
--   arXiv:2606.16743v1, Remark on randomization, p. 13

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

open MeasureTheory

namespace ShapleyFair

/-- The three clauses of the Section 3.3 randomization remark. -/
theorem randomization_remark {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (μ : Measure (Allocation n m)) [IsProbabilityMeasure μ]
    (hsupport : μ {x | Feasible x} = 1)
    (hintX : Integrable (fun x : Allocation n m => x) μ)
    (hintV : ∀ i, Integrable (fun x : Allocation n m => I.value i (x i)) μ) :
    let mean : Allocation n m := ∫ x, x ∂μ
    Feasible mean ∧
      (∀ i, I.value i (mean i) ≥ ∫ x, I.value i (x i) ∂μ) ∧
      (IsLinear I → ∀ i, I.value i (mean i) = ∫ x, I.value i (x i) ∂μ) ∧
      (∀ α : ℝ, 1 ≤ α →
        (∀ i, ∫ x, I.value i (x i) ∂μ ≥ shapleyValue I i / α) →
        IsSVF I α mean) := by sorry

end ShapleyFair
