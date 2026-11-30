-- Prove2me | Theorems.hex_5a.hex_ba.Thm_GroundTheory_Global_enatCard_quotient_le_iff
-- name    : GroundTheory.Global.enatCard_quotient_le_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:17:55.369076+00:00
-- url     : https://prove2.me/theorems/5aba3771-8024-570d-87be-54a4d57ccfb4
-- title:
--   Global: enat Card quotient le iff
-- statement:
--   The Global construction uses the enat Card quotient le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L12-L20

import Mathlib
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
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
open NumberField Module Polynomial IntermediateField
variable {G G' : Type*} [Group G] [Group G']

theorem GroundTheory.Global.enatCard_quotient_le_iff (H : Subgroup G) (n : ℕ) :
    ENat.card (G ⧸ H) ≤ n ↔ H.index ≠ 0 ∧ H.index ≤ n := by sorry
