-- Prove2me | Theorems.hex_6f.hex_98.Thm_GroundTheory_PAdicHodge_PhiModule_adaptedBasis_repr_inl
-- name    : GroundTheory.PAdicHodge.PhiModule.adaptedBasis_repr_inl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:54.014866+00:00
-- url     : https://prove2.me/theorems/6f98bfee-d53b-5e46-800a-f6504ddc8ab3
-- title:
--   Phi Module: adapted Basis repr inl
-- statement:
--   The Phi Module construction uses the adapted Basis repr inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L84-L86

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

theorem GroundTheory.PAdicHodge.PhiModule.adaptedBasis_repr_inl (x : M) (i : κ) :
    (adaptedBasis hc bN bN').repr x (Sum.inl i) = bN.repr (N.projectionOnto N' hc x) i := by sorry
