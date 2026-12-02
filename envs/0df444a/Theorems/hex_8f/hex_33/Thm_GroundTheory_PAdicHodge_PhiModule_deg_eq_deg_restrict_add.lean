-- Prove2me | Theorems.hex_8f.hex_33.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq_deg_restrict_add
-- name    : GroundTheory.PAdicHodge.PhiModule.deg_eq_deg_restrict_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:48:31.845107+00:00
-- url     : https://prove2.me/theorems/8f33759d-33e3-54ea-bcf7-be9b2e3f3821
-- title:
--   Phi Module: deg eq deg restrict add
-- statement:
--   The Phi Module construction uses the deg eq deg restrict add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L174-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L174-L185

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
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]

theorem GroundTheory.PAdicHodge.PhiModule.deg_eq_deg_restrict_add (v : UnitOrd R φ) {Φ : M →ₛₗ[φ] M}
    (hΦ : IsPhiModule Φ) {N : Submodule R M} (h : IsStable Φ N) [Module.IsTorsionFree R (M ⧸ N)]
    [Module.Free R N] [Module.Finite R N] [Module.Free R (M ⧸ N)] :
    deg v Φ = deg v (restrict Φ N h) + deg v (quot Φ N h) := by sorry
