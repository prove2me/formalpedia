-- Prove2me | Theorems.hex_97.hex_d1.Thm_P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52
-- name    : P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:04:14.436551+00:00
-- url     : https://prove2.me/theorems/97d19e6e-7574-4843-bef1-826db270d4dd
-- title:
--   P2 M Upper Theory Esk Upper Half Plane Coordinates cont   06104be5de52: P2 M Upper Theory Esk Upper Half Plane Coordinates cont   06104be5de52
-- statement:
--   The P2 M Upper Theory Esk Upper Half Plane Coordinates cont   06104be5de52 construction uses the P2 M Upper Theory Esk Upper Half Plane Coordinates cont   06104be5de52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UpperHalfPlaneCoordinatesProof.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UpperHalfPlaneCoordinatesProof.lean#L12-L13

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

theorem P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52 : Continuous (fun p : ℝ × ℝ => Ψ p.1 p.2) := by sorry

alias «UpperTheory».«Esk».«UpperHalfPlaneCoordinates».«cont_Ψ» := P2M_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont___06104be5de52
