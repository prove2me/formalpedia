-- Prove2me | Theorems.hex_cc.hex_af.Thm_DeGiorgi_norm_fderiv_eq_norm_partials_local
-- name    : DeGiorgi.norm_fderiv_eq_norm_partials_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:08:33.647801+00:00
-- url     : https://prove2.me/theorems/ccaf9a18-6a0b-524b-bd52-0a412fb78d3c
-- title:
--   De Giorgi: norm fderiv eq norm partials local
-- statement:
--   The De Giorgi construction uses the norm fderiv eq norm partials local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L546-L574
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L546-L574

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.norm_fderiv_eq_norm_partials_local
    {f : E → ℝ} {x : E} :
    ‖fderiv ℝ f x‖ =
      ‖WithLp.toLp 2
        (fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1))‖ := by sorry
