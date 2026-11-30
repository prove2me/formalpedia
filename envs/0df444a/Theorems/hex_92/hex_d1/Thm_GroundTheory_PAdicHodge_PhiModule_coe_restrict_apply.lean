-- Prove2me | Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
-- name    : GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:07.883482+00:00
-- url     : https://prove2.me/theorems/92d1500a-2338-43bc-bfd1-96eac3c2fca1
-- title:
--   Phi Module: coe restrict apply
-- statement:
--   The Phi Module construction uses the coe restrict apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L26-L27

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

theorem GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply (Φ : M →ₛₗ[φ] M) (N : Submodule R M) (h : IsStable Φ N)
    (x : N) : (restrict Φ N h x : M) = Φ (x : M) := by sorry

attribute [defeq] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
