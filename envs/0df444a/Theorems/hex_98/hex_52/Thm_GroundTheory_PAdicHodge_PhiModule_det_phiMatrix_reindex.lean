-- Prove2me | Theorems.hex_98.hex_52.Thm_GroundTheory_PAdicHodge_PhiModule_det_phiMatrix_reindex
-- name    : GroundTheory.PAdicHodge.PhiModule.det_phiMatrix_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:46.690685+00:00
-- url     : https://prove2.me/theorems/9852d0d7-1a7e-52f1-9433-d9193fa5c03b
-- title:
--   Phi Module: det phi Matrix reindex
-- statement:
--   The Phi Module construction uses the det phi Matrix reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L107-L110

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

theorem GroundTheory.PAdicHodge.PhiModule.det_phiMatrix_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b : Basis ι R M)
    (e : ι ≃ ι') (Φ : M →ₛₗ[φ] M) :
    (phiMatrix (b.reindex e) Φ).det = (phiMatrix b Φ).det := by sorry
