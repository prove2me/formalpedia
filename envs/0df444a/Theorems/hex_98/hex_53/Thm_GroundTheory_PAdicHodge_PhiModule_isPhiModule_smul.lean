-- Prove2me | Theorems.hex_98.hex_53.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_smul
-- name    : GroundTheory.PAdicHodge.PhiModule.isPhiModule_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:19:41.607852+00:00
-- url     : https://prove2.me/theorems/9853899d-e417-442b-a300-75acfdce9cf1
-- title:
--   Phi Module: is Phi Module smul
-- statement:
--   The Phi Module construction uses the is Phi Module smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L205-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L205-L211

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
variable (v : UnitOrd R φ) [Nontrivial R]
variable [Module.Free R M] [Module.Finite R M]

theorem GroundTheory.PAdicHodge.PhiModule.isPhiModule_smul {Φ : M →ₛₗ[φ] M} (h : IsPhiModule Φ) (c : Rˣ) :
    IsPhiModule ((c : R) • Φ) := by sorry
