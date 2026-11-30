-- Prove2me | Theorems.hex_bb.hex_73.Thm_GlobalTheory_OffDiagK_row_sum
-- name    : GlobalTheory.OffDiagK.row_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:24.710532+00:00
-- url     : https://prove2.me/theorems/bb734b81-5bf8-5384-820e-008a6d3d8f08
-- title:
--   Off Diag K: row sum
-- statement:
--   The Off Diag K construction uses the row sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L34-L44

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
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
open GlobalTheory GlobalTheory.OffDiagK

theorem GlobalTheory.OffDiagK.row_sum {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : M * Jm ε * Mᴴ = Jm ε) (a : Fin n) :
    ∑ b, sgn ε b * ‖M a b‖ ^ 2 = sgn ε a := by sorry
