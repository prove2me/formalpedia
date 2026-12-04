-- Prove2me | Theorems.hex_60.hex_3d.Thm_GroundTheory_PAdicHodge_PhiModule_coe_iterate_restrict
-- name    : GroundTheory.PAdicHodge.PhiModule.coe_iterate_restrict
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:40.402332+00:00
-- url     : https://prove2.me/theorems/603d4856-4abf-597b-9990-e040c8b03f44
-- title:
--   Phi Module: coe iterate restrict
-- statement:
--   The Phi Module construction uses the coe iterate restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L82-L88

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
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
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {R : Type*} [CommRing R] {φ : R →+* R}

theorem GroundTheory.PAdicHodge.PhiModule.coe_iterate_restrict [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {Φ : M →ₛₗ[φ] M} {N : Submodule R M}
    [Module.Free R N] [Module.Finite R N] (h : IsStable Φ N) : ∀ (d : ℕ) (x : N),
    ((iterate (restrict Φ N h) d x : N) : M) = iterate Φ d (x : M)
  := by sorry
