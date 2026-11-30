-- Prove2me | Theorems.hex_7c.hex_ef.Thm_GroundTheory_PAdicHodge_PhiModule_deg_smul
-- name    : GroundTheory.PAdicHodge.PhiModule.deg_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:00.851609+00:00
-- url     : https://prove2.me/theorems/7cef248e-caf4-5a7f-9b52-969521cd6b44
-- title:
--   Phi Module: deg smul
-- statement:
--   The Phi Module construction uses the deg smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L213-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L213-L225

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

theorem GroundTheory.PAdicHodge.PhiModule.deg_smul {Φ : M →ₛₗ[φ] M} (h : IsPhiModule Φ) (c : Rˣ) :
    deg v ((c : R) • Φ) = deg v Φ + Module.finrank R M * v.ord c := by sorry
