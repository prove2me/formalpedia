-- Prove2me | Theorems.hex_a5.hex_03.Thm_GroundTheory_PAdicHodge_PhiModule_det_phiMatrix_adapted
-- name    : GroundTheory.PAdicHodge.PhiModule.det_phiMatrix_adapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:14.447227+00:00
-- url     : https://prove2.me/theorems/a50334e9-8498-43d4-a6c5-76225bb14a3d
-- title:
--   Phi Module: det phi Matrix adapted
-- statement:
--   The Phi Module construction uses the det phi Matrix adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L101-L116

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
variable {N N' : Submodule R M} (hc : IsCompl N N') {κ κ' : Type*} [Fintype κ] [Fintype κ']
  [DecidableEq κ] [DecidableEq κ'] (bN : Basis κ R N) (bN' : Basis κ' R N')

theorem GroundTheory.PAdicHodge.PhiModule.det_phiMatrix_adapted (Φ : M →ₛₗ[φ] M) (h : IsStable Φ N) :
    (phiMatrix (adaptedBasis hc bN bN') Φ).det =
      (phiMatrix bN (restrict Φ N h)).det * (phiMatrix (quotBasis hc bN') (quot Φ N h)).det := by sorry
