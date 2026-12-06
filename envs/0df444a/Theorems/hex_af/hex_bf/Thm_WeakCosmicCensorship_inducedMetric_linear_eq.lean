-- Prove2me | Theorems.hex_af.hex_bf.Thm_WeakCosmicCensorship_inducedMetric_linear_eq
-- name    : WeakCosmicCensorship.inducedMetric_linear_eq
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T01:27:54.159478+00:00
-- url     : https://prove2.me/theorems/afbf5df6-906f-5933-bca7-83a1eabcf7c1
-- title:
--   Induced metric of an affine embedding
-- statement:
--   Pulling a constant ambient metric back along an affine embedding gives the metric written as the ambient metric contracted with the two image vectors.
-- source:
--   Physlib gravitation branch, weak cosmic censorship development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The induced metric of an affine embedding is constant along the slice. -/
theorem inducedMetric_linear_eq (G : Matrix (Fin 4) (Fin 4) ℝ) (M : Coords3 →L[ℝ] Coords) (x : Coords3) (a b : Fin 3) :
    inducedMetric (fun _ => G) (⇑M) x a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * M (dir3 a) A * M (dir3 b) B := by
  sorry
end WeakCosmicCensorship
