-- Prove2me | Theorems.hex_da.hex_6d.Thm_GlobalTheory_OffDiagK_offdiag_zero
-- name    : GlobalTheory.OffDiagK.offdiag_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:51:34.247659+00:00
-- url     : https://prove2.me/theorems/da6d0b18-b55f-466d-b010-5d4448dc7e58
-- title:
--   Off Diag K: offdiag zero
-- statement:
--   The Off Diag K construction uses the offdiag zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L71-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact.lean#L71-L89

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

theorem GlobalTheory.OffDiagK.offdiag_zero {n : ℕ} (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : Mᴴ * Jm ε * M = Jm ε) (hTF : ∀ a b, ε a = true → ε b = false → M a b = 0) :
    ∀ a b, ε a = false → ε b = true → M a b = 0 := by sorry
