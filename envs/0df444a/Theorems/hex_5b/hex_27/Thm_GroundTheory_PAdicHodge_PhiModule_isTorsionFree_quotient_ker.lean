-- Prove2me | Theorems.hex_5b.hex_27.Thm_GroundTheory_PAdicHodge_PhiModule_isTorsionFree_quotient_ker
-- name    : GroundTheory.PAdicHodge.PhiModule.isTorsionFree_quotient_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:36.456819+00:00
-- url     : https://prove2.me/theorems/5b27ba1c-dda5-59af-a526-1b22f8624cd8
-- title:
--   Phi Module: is Torsion Free quotient ker
-- statement:
--   The Phi Module construction uses the is Torsion Free quotient ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L255-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L255-L260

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
variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
variable {f : M →ₗ[R] M₂} {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂}

theorem GroundTheory.PAdicHodge.PhiModule.isTorsionFree_quotient_ker [IsDomain R] [Module.IsTorsionFree R M₂] (f : M →ₗ[R] M₂) :
    Module.IsTorsionFree R (M ⧸ LinearMap.ker f) := by sorry
