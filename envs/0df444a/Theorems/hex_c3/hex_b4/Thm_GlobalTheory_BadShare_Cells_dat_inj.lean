-- Prove2me | Theorems.hex_c3.hex_b4.Thm_GlobalTheory_BadShare_Cells_dat_inj
-- name    : GlobalTheory.BadShare.Cells.dat_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:35:51.012205+00:00
-- url     : https://prove2.me/theorems/c3b4d39a-bdfe-46e7-ad08-c8d0c1814b2a
-- title:
--   Cells: dat inj
-- statement:
--   The Cells construction uses the dat inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRelevantBruhatCellsLevelDatum.lean#L162-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRelevantBruhatCellsLevelDatum.lean#L162-L170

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

theorem GlobalTheory.BadShare.Cells.dat_inj {k : ℕ} (hk : 0 < k) : Function.Injective (dat (F := F) k) := by sorry
