-- Prove2me | Theorems.hex_80.hex_cd.Thm_GroundTheory_Global_IdeleClassLimit_fixedModule_openSubgroup
-- name    : GroundTheory.Global.IdeleClassLimit.fixedModule_openSubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:04:28.72452+00:00
-- url     : https://prove2.me/theorems/80cda41b-5243-5fe9-b450-e2154da1fda0
-- title:
--   Idele Class Limit: fixed Module open Subgroup
-- statement:
--   The Idele Class Limit construction uses the fixed Module open Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Invariants.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Invariants.lean#L107-L110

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

theorem GroundTheory.Global.IdeleClassLimit.fixedModule_openSubgroup (U : OpenSubgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) :
    fixedModule IdeleClassLimit (U : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) = (of (ofOpenSubgroup U)).range := by sorry
