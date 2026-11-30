-- Prove2me | Theorems.hex_ad.hex_04.Thm_GroundTheory_PAdicHodge_PhiModule_repr_phi
-- name    : GroundTheory.PAdicHodge.PhiModule.repr_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:13:20.321905+00:00
-- url     : https://prove2.me/theorems/ad047303-4066-4143-a77f-16c9d63dad6a
-- title:
--   Phi Module: repr phi
-- statement:
--   The Phi Module construction uses the repr phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L27-L33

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

theorem GroundTheory.PAdicHodge.PhiModule.repr_phi (b : Basis ι R M) (Φ : M →ₛₗ[φ] M) (x : M) :
    ⇑(b.repr (Φ x)) = (phiMatrix b Φ).mulVec (fun j => φ (b.repr x j)) := by sorry
