-- Prove2me | Theorems.hex_8c.hex_a1.Thm_Moise_exists_wild_arc_3d
-- name    : Moise.exists_wild_arc_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:28:32.344175+00:00
-- url     : https://prove2.me/theorems/8ca1d775-9be5-5139-aa93-b748e79ef535
-- title:
--   Existence of a Wild Arc in R^3 (Theorem 18.8)
-- statement:
--   There exists a continuous injective map $\alpha : [0, 1] \to \mathbb{R}^3$ whose image is not tame in $\mathbb{R}^3$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 18, Theorem 18.8 (Louis Antoine), p. 132

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_ef.hex_3e.Def_Moise_Tame3D

namespace Moise

theorem exists_wild_arc_3d :
    ∃ α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3),
      Continuous α ∧ Function.Injective α ∧ ¬ IsTameInSpace (Set.range α) := by sorry

end Moise
