-- Prove2me | Theorems.hex_75.hex_9e.Thm_GroundTheory_PAdicHodge_PhiModule_degIn_iterate
-- name    : GroundTheory.PAdicHodge.PhiModule.degIn_iterate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:29.83803+00:00
-- url     : https://prove2.me/theorems/759ed57e-939c-4aa6-ad12-a00b9d3520ad
-- title:
--   Phi Module: deg In iterate
-- statement:
--   The Phi Module construction uses the deg In iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L270-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L270-L290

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

theorem GroundTheory.PAdicHodge.PhiModule.degIn_iterate (b : Basis ι R M) {Φ : M →ₛₗ[φ] M} (h : IsPhiModule Φ)
    (h' : ∀ d, IsPhiModule (iterate Φ d)) (d : ℕ) :
    degIn (v.pow d) b (iterate Φ d) (h' d) = d * degIn v b Φ h := by sorry
