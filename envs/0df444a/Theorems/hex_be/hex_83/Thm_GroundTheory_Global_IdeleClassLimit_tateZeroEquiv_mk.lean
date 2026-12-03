-- Prove2me | Theorems.hex_be.hex_83.Thm_GroundTheory_Global_IdeleClassLimit_tateZeroEquiv_mk
-- name    : GroundTheory.Global.IdeleClassLimit.tateZeroEquiv_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:04:47.160772+00:00
-- url     : https://prove2.me/theorems/be8373d8-ec38-5fd2-b6b8-dfeee1f3c15d
-- title:
--   Idele Class Limit: tate Zero Equiv mk
-- statement:
--   The Idele Class Limit construction uses the tate Zero Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Invariants.lean#L199-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Invariants.lean#L199-L203

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_a8.hex_a9.Def_GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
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
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield

theorem GroundTheory.Global.IdeleClassLimit.tateZeroEquiv_mk {F E : FiniteSubfield} (h : F ≤ E) (c : IdeleClassGroup F.1) :
    tateZeroEquiv h (fixedEquiv F c : tateZero IdeleClassLimit F.1.fixingSubgroup
      E.1.fixingSubgroup) = (c : IdeleClassGroup F.1 ⧸ (FiniteSubfield.ideleClassNorm h).range) := by sorry
