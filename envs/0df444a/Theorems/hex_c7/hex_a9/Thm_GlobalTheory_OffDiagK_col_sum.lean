-- Prove2me | Theorems.hex_c7.hex_a9.Thm_GlobalTheory_OffDiagK_col_sum
-- name    : GlobalTheory.OffDiagK.col_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:51:19.548803+00:00
-- url     : https://prove2.me/theorems/c7a93e3d-1570-5bd3-8a33-efc3fb19ef7b
-- title:
--   Off Diag K: col sum
-- statement:
--   The Off Diag K construction uses the col sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L22-L32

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

theorem GlobalTheory.OffDiagK.col_sum {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : Mᴴ * Jm ε * M = Jm ε) (b : Fin n) :
    ∑ a, sgn ε a * ‖M a b‖ ^ 2 = sgn ε b := by sorry
