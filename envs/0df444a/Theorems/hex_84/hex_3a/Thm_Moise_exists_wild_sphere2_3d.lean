-- Prove2me | Theorems.hex_84.hex_3a.Thm_Moise_exists_wild_sphere2_3d
-- name    : Moise.exists_wild_sphere2_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:27:33.21764+00:00
-- url     : https://prove2.me/theorems/843a827c-f301-5afe-a803-bbcc385258d7
-- title:
--   Existence of a Wild 2-Sphere in R^3 (Theorem 18.7)
-- statement:
--   There exists a continuous injective map $\gamma : S^2 \to \mathbb{R}^3$ whose image is not tame in $\mathbb{R}^3$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 18, Theorem 18.7 (Louis Antoine), p. 132

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_ef.hex_3e.Def_Moise_Tame3D

namespace Moise

theorem exists_wild_sphere2_3d :
    ∃ γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3),
      Continuous γ ∧ Function.Injective γ ∧ ¬ IsTameInSpace (Set.range γ) := by sorry

end Moise
