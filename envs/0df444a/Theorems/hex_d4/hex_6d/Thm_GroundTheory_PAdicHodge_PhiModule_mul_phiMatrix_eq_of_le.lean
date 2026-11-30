-- Prove2me | Theorems.hex_d4.hex_6d.Thm_GroundTheory_PAdicHodge_PhiModule_mul_phiMatrix_eq_of_le
-- name    : GroundTheory.PAdicHodge.PhiModule.mul_phiMatrix_eq_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:06.602968+00:00
-- url     : https://prove2.me/theorems/d46d6245-f42b-5241-97d9-adb58bc1bc71
-- title:
--   Phi Module: mul phi Matrix eq of le
-- statement:
--   The Phi Module construction uses the mul phi Matrix eq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L191-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L191-L211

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

theorem GroundTheory.PAdicHodge.PhiModule.mul_phiMatrix_eq_of_le {Φ : M →ₛₗ[φ] M} {I N : Submodule R M} (hIN : I ≤ N)
    (hI : IsStable Φ I) (hN : IsStable Φ N) (bI : Basis ι R I) (bN : Basis ι R N) :
    (Matrix.of fun k j => bN.repr (Submodule.inclusion hIN (bI j)) k) *
        phiMatrix bI (restrict Φ I hI) =
      phiMatrix bN (restrict Φ N hN) *
        (Matrix.of fun k j => bN.repr (Submodule.inclusion hIN (bI j)) k).map φ := by sorry
