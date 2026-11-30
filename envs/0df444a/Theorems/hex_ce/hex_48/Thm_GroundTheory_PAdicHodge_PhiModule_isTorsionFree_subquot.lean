-- Prove2me | Theorems.hex_ce.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_isTorsionFree_subquot
-- name    : GroundTheory.PAdicHodge.PhiModule.isTorsionFree_subquot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:19:31.497396+00:00
-- url     : https://prove2.me/theorems/ce48a9b1-dd01-43b5-a918-8768b4f2100a
-- title:
--   Phi Module: is Torsion Free subquot
-- statement:
--   The Phi Module construction uses the is Torsion Free subquot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L284-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L284-L289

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
variable {Φ : M →ₛₗ[φ] M} {N N' : Submodule R M}

theorem GroundTheory.PAdicHodge.PhiModule.isTorsionFree_subquot [IsDomain R] [Module.IsTorsionFree R (M ⧸ N)] :
    Module.IsTorsionFree R (N' ⧸ inSub N N') := by sorry
