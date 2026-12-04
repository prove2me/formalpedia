-- Prove2me | Theorems.hex_5f.hex_00.Thm_GroundTheory_ProfCoh_IdeleLimit_smul_of_eq_of_ideleEquiv
-- name    : GroundTheory.ProfCoh.IdeleLimit.smul_of_eq_of_ideleEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:50.416112+00:00
-- url     : https://prove2.me/theorems/5f008ba5-adb6-5b20-86fd-451cfdb27f11
-- title:
--   Idele Limit: smul of eq of idele Equiv
-- statement:
--   The Idele Limit construction uses the smul of eq of idele Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Invariants.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Invariants.lean#L19-L22

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
open FiniteSubfield

theorem GroundTheory.ProfCoh.IdeleLimit.smul_of_eq_of_ideleEquiv {M : FiniteSubfield} (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (τ : M.1 ≃+* M.1)
    (h : ∀ x : M.1, σ x = τ x) (x : IdeleGroup M.1) :
    σ • of M x = of M (ideleEquiv τ x) := by sorry
