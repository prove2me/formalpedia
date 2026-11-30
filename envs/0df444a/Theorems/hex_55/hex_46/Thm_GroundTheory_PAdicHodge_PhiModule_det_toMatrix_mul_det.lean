-- Prove2me | Theorems.hex_55.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_det_toMatrix_mul_det
-- name    : GroundTheory.PAdicHodge.PhiModule.det_toMatrix_mul_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:19:03.675972+00:00
-- url     : https://prove2.me/theorems/55463184-2eb4-488c-a55c-d929f40337fc
-- title:
--   Phi Module: det to Matrix mul det
-- statement:
--   The Phi Module construction uses the det to Matrix mul det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L92-L95

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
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

theorem GroundTheory.PAdicHodge.PhiModule.det_toMatrix_mul_det (b b' : Basis ι R M) (Φ : M →ₛₗ[φ] M) :
    (b.toMatrix b').det * (phiMatrix b' Φ).det = (phiMatrix b Φ).det * φ (b.toMatrix b').det := by sorry
