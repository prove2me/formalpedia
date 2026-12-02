-- Prove2me | Theorems.hex_63.hex_dd.Thm_DeGiorgi_unitBallRetraction_eq_inversion_of_mem_outerShell
-- name    : DeGiorgi.unitBallRetraction_eq_inversion_of_mem_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:02:56.513455+00:00
-- url     : https://prove2.me/theorems/63ddd246-1e61-55ef-a3e0-1da2ff80bfb8
-- title:
--   De Giorgi: unit Ball Retraction eq inversion of mem outer Shell
-- statement:
--   The De Giorgi construction uses the unit Ball Retraction eq inversion of mem outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L48-L53
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L48-L53

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.unitBallRetraction_eq_inversion_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallRetraction (d := d) x = EuclideanGeometry.inversion (0 : E) 1 x := by sorry
