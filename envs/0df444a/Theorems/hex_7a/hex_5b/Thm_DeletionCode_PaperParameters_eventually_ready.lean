-- Prove2me | Theorems.hex_7a.hex_5b.Thm_DeletionCode_PaperParameters_eventually_ready
-- name    : DeletionCode.PaperParameters.eventually_ready
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T05:49:35.119297+00:00
-- url     : https://prove2.me/theorems/7a5b3e44-4832-40d0-af68-f1bb8c116a09
-- title:
--   Paper Parameters: eventually ready
-- statement:
--   All concrete fixed thresholds can be imposed together for large n.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/PaperParameters.lean#L70-L74
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/PaperParameters.lean#L70-L74

import Definitions.hex_20.hex_b6.Def_DeletionCode_UniqueWordParameters
import Definitions.hex_be.hex_d7.Def_DeletionCode_HeaderRecovery
import Mathlib.Analysis.Asymptotics.Defs
import Definitions.hex_1f.hex_93.Def_DeletionCode_PaperParameters
set_option autoImplicit true
open DeletionCode DeletionCode.PaperParameters
open Filter Asymptotics
open scoped Topology

theorem DeletionCode.PaperParameters.eventually_ready (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ L n ≤ n ∧ M ≤ L n := by sorry
