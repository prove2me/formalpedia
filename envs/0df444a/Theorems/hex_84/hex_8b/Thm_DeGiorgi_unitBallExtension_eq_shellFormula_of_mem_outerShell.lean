-- Prove2me | Theorems.hex_84.hex_8b.Thm_DeGiorgi_unitBallExtension_eq_shellFormula_of_mem_outerShell
-- name    : DeGiorgi.unitBallExtension_eq_shellFormula_of_mem_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:07:54.285489+00:00
-- url     : https://prove2.me/theorems/848bb023-8b2b-56b9-ad31-ca200d123d4a
-- title:
--   De Giorgi: unit Ball Extension eq shell Formula of mem outer Shell
-- statement:
--   The De Giorgi construction uses the unit Ball Extension eq shell Formula of mem outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L271-L275
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L271-L275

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

theorem DeGiorgi.unitBallExtension_eq_shellFormula_of_mem_outerShell
    {u : E → ℝ} {x : E} (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallExtension (d := d) u x = unitBallShellFormula (d := d) u x := by sorry
