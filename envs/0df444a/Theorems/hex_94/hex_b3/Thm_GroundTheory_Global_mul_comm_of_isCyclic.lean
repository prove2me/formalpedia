-- Prove2me | Theorems.hex_94.hex_b3.Thm_GroundTheory_Global_mul_comm_of_isCyclic
-- name    : GroundTheory.Global.mul_comm_of_isCyclic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:48.665397+00:00
-- url     : https://prove2.me/theorems/94b39d08-fbe0-57dc-bfa6-41893b6c0a97
-- title:
--   Global: mul comm of is Cyclic
-- statement:
--   The Global construction uses the mul comm of is Cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L51-L55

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

theorem GroundTheory.Global.mul_comm_of_isCyclic [IsCyclic G] (a b : G) : a * b = b * a := by sorry
