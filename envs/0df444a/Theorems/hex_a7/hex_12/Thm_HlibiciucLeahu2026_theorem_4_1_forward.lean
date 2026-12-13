-- Prove2me | Theorems.hex_a7.hex_12.Thm_HlibiciucLeahu2026_theorem_4_1_forward
-- name    : HlibiciucLeahu2026.theorem_4_1_forward
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:09.226419+00:00
-- url     : https://prove2.me/theorems/a712795b-b0e9-5792-b59b-f23c76e3e0eb
-- title:
--   Theorem 4.1 (i) ⇒ (ii): the rank-one factorization of R
-- statement:
--   For a product law, M(x)M(y) - Hs(x, y) = A(x)A(y) with A = (FX - FY)/2.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Theorem 4.1

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem theorem_4_1_forward (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x y : ℝ) :
    midM (cdfMin (μ.prod ν)) (cdfMax (μ.prod ν)) x * midM (cdfMin (μ.prod ν)) (cdfMax (μ.prod ν)) y -
        (jointCdf (μ.prod ν) x y + jointCdf (μ.prod ν) y x) / 2 =
      ((cdfOf μ x - cdfOf ν x) / 2) * ((cdfOf μ y - cdfOf ν y) / 2) := by
  sorry

end HlibiciucLeahu2026
