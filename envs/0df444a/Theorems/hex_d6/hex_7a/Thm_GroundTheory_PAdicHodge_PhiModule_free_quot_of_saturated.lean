-- Prove2me | Theorems.hex_d6.hex_7a.Thm_GroundTheory_PAdicHodge_PhiModule_free_quot_of_saturated
-- name    : GroundTheory.PAdicHodge.PhiModule.free_quot_of_saturated
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:58.946253+00:00
-- url     : https://prove2.me/theorems/d67a6ac4-0178-5844-8fa0-c10c3df0ba34
-- title:
--   Phi Module: free quot of saturated
-- statement:
--   The Phi Module construction uses the free quot of saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L131-L133

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]

theorem GroundTheory.PAdicHodge.PhiModule.free_quot_of_saturated (N : Submodule R M) [Module.IsTorsionFree R (M ⧸ N)] :
    Module.Free R (M ⧸ N) := by sorry
