-- Prove2me | Theorems.hex_5e.hex_02.Thm_GroundTheory_Global_finrank_le_index_range_ideleClassNorm
-- name    : GroundTheory.Global.finrank_le_index_range_ideleClassNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:09:16.563156+00:00
-- url     : https://prove2.me/theorems/5e028e0f-7cd9-5675-b32b-88499db3a194
-- title:
--   Global: finrank le index range idele Class Norm
-- statement:
--   The Global construction uses the finrank le index range idele Class Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/FirstInequality.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/FirstInequality.lean#L92-L98

import Mathlib
import Definitions.hex_b5.hex_6a.Def_GroundTheory_GlobalFields_FirstInequality_HerbrandClass
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.Global.finrank_le_index_range_ideleClassNorm [IsCyclic Gal(L/K)] :
    finrank K L ≤ (ideleClassNorm K L).range.index ∧ (ideleClassNorm K L).range.index ≠ 0 := by sorry
