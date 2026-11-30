-- Prove2me | Theorems.hex_a2.hex_0d.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_meas_pres
-- name    : UpperTheory.Esk.UpperHalfPlaneCoordinates.meas_pres
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:34.212104+00:00
-- url     : https://prove2.me/theorems/a20d549f-7986-43f7-a67f-8c7b573534e2
-- title:
--   Upper Half Plane Coordinates: meas pres
-- statement:
--   The Upper Half Plane Coordinates construction uses the meas pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UpperHalfPlaneCoordinatesProof.lean#L66-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UpperHalfPlaneCoordinatesProof.lean#L66-L123

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates

theorem UpperTheory.Esk.UpperHalfPlaneCoordinates.meas_pres : MeasurePreserving (fun p : ℝ × {y : ℝ // y ≠ 0} => pt p.1 p.2.1 p.2.2)
    ((volume : Measure ℝ).prod ((Measure.comap Subtype.val volume).withDensity
      fun y => ENNReal.ofReal (1 / |y.1|))) volume := by sorry
