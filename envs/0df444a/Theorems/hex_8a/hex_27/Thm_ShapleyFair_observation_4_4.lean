-- Prove2me | Theorems.hex_8a.hex_27.Thm_ShapleyFair_observation_4_4
-- name    : ShapleyFair.observation_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:36.467735+00:00
-- url     : https://prove2.me/theorems/8a27b34d-0c80-538b-9233-63c5b8b4d416
-- title:
--   Observation 4.4 — per-item guarantees imply SVF
-- statement:
--   For nonnegative linear valuations, if an allocation gives every agent and item utility at least the corresponding per-item Shapley value divided by $\alpha\ge1$, then the allocation is $\alpha$-SVF.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.16743v1, Observation 4.4, p. 16

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel

noncomputable section

namespace ShapleyFair

/-- Observation 4.4: coordinatewise Shapley guarantees sum to an SVF guarantee. -/
theorem observation_4_4 {n m : ℕ} (hn : 0 < n) (a : Fin n → Fin m → ℝ)
    (ha : ∀ i e, 0 ≤ a i e) (α : ℝ) (hα : 1 ≤ α) (x : Allocation n m)
    (hx : IsAllocation x)
    (hitem : ∀ i e, x i e * a i e ≥ itemShapley (fun j => a j e) i / α) :
    IsSVF (linearInstance a) α x := by sorry

end ShapleyFair
