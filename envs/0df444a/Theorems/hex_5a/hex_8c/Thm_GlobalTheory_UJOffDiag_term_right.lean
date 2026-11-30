-- Prove2me | Theorems.hex_5a.hex_8c.Thm_GlobalTheory_UJOffDiag_term_right
-- name    : GlobalTheory.UJOffDiag.term_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:01.694086+00:00
-- url     : https://prove2.me/theorems/5a8ca7ce-7b4b-4ea9-a4dd-c9f7aa90bd90
-- title:
--   UJOff Diag: term right
-- statement:
--   The UJOff Diag construction uses the term right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPseudoUnitaryOffDiagNormSublevel.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPseudoUnitaryOffDiagNormSublevel.lean#L24-L27

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.UJOffDiag
open Formalism.REAL

theorem GlobalTheory.UJOffDiag.term_right (z : ℂ) (e : Bool) :
    z * (if e then (1 : ℂ) else -1) * star z = ((sgn e * ‖z‖ ^ 2 : ℝ) : ℂ) := by sorry
