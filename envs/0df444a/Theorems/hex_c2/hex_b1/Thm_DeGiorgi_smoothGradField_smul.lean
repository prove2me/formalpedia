-- Prove2me | Theorems.hex_c2.hex_b1.Thm_DeGiorgi_smoothGradField_smul
-- name    : DeGiorgi.smoothGradField_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:12.124165+00:00
-- url     : https://prove2.me/theorems/c2b1feb7-472f-5b81-a911-b3d1c83913e3
-- title:
--   De Giorgi: smooth Grad Field smul
-- statement:
--   The De Giorgi construction uses the smooth Grad Field smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L94-L103
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L94-L103

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.smoothGradField_smul
    (c : ℝ) {u : E → ℝ} :
    smoothGradField (fun x => c * u x) =
      fun x => c • smoothGradField u x := by sorry
