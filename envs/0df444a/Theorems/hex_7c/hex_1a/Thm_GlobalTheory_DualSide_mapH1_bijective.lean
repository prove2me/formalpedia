-- Prove2me | Theorems.hex_7c.hex_1a.Thm_GlobalTheory_DualSide_mapH1_bijective
-- name    : GlobalTheory.DualSide.mapH1_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:40.857285+00:00
-- url     : https://prove2.me/theorems/7c1a5003-9226-536d-bba8-0abb848f64d2
-- title:
--   Dual Side: map H1 bijective
-- statement:
--   The Dual Side construction uses the map H1 bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedDualEvalBidualApply.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedDualEvalBidualApply.lean#L42-L56

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.DualSide
variable {R : Type*} [CommRing R] {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
  {M' : Type*} [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
  {P : Type*} [AddCommGroup P] [Module R P] [TopologicalSpace P]
  [IsTopologicalAddGroup P] [ContinuousConstSMul R P]

theorem GlobalTheory.DualSide.mapH1_bijective (rho : Representation R G M) (rho' : Representation R G M')
    (u : M ≃ₗ[R] M') (hu : Continuous u.toLinearMap) (hu' : Continuous u.symm.toLinearMap)
    (he : ∀ g m, u.toLinearMap (rho g m) = rho' g (u.toLinearMap m)) :
    Function.Bijective (mapH1 rho rho' u.toLinearMap hu he) := by sorry
