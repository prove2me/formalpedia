-- Prove2me | Theorems.hex_c6.hex_0f.Thm_GlobalTheory_BadShare_Cells_perm_val
-- name    : GlobalTheory.BadShare.Cells.perm_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:36:21.668272+00:00
-- url     : https://prove2.me/theorems/c60f1c2a-614f-40ad-81de-e0702f7ba0a7
-- title:
--   Cells: perm val
-- statement:
--   The Cells construction uses the perm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRelevantBruhatCellsLevelDatum.lean#L149-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRelevantBruhatCellsLevelDatum.lean#L149-L149

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_7c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Cells
variable {F : Type} [Field F]

theorem GlobalTheory.BadShare.Cells.perm_val {k N : ℕ} (hk : k < N) {d : ℕ → F} (h : Good k d) (b : Fin N) : (perm hk h b : ℕ) = sg k d b := by sorry
