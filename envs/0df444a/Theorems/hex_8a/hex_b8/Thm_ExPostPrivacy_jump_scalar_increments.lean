-- Prove2me | Theorems.hex_8a.hex_b8.Thm_ExPostPrivacy_jump_scalar_increments
-- name    : ExPostPrivacy.jump_scalar_increments
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:38:24.972769+00:00
-- url     : https://prove2.me/theorems/8ab85f1f-d038-5fcb-9ce2-1d0412e9f387
-- title:
--   Independent increments and terminal level of scalar marked Laplace noise
-- statement:
--   The scalar marked jump seed is normalized. On any deterministic decreasing grid inside the cutoff interval, the successive differences and terminal level in any fixed finite prefix are jointly independent. Each difference has the zero-atom and Laplace mixture law with the indicated scale ratio, while the last level has the Laplace law at the last scale. Repeated scales are permitted.
-- source:
--   Supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem D.1. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem jump_scalar_increments (η U : ℝ) (hη : 0 < η) (hU : η ≤ U) :
    IsProbabilityMeasure (jumpLaw η U) ∧
    ∀ (g : Schedule), (∀ n, η ≤ g.t n ∧ g.t n ≤ U) →
    ∀ n : ℕ, let f := fun (i : Fin (n+1)) (z : JumpSeed) =>
      if i.val = n then jumps η U (g.t n).toNNReal z
      else jumps η U (g.t i.val).toNNReal z - jumps η U (g.t (i.val+1)).toNNReal z
    iIndepFun f (jumpLaw η U) ∧
    ∀ i : Fin (n+1), (jumpLaw η U).map (f i) =
      if i.val = n then PrivLearn.Generic.laplace (g.t n)
      else lapStep (g.t i.val) (g.t (i.val+1)) := by sorry

end ExPostPrivacy
