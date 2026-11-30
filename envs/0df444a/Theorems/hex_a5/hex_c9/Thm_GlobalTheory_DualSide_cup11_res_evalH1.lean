-- Prove2me | Theorems.hex_a5.hex_c9.Thm_GlobalTheory_DualSide_cup11_res_evalH1
-- name    : GlobalTheory.DualSide.cup11_res_evalH1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:34.516164+00:00
-- url     : https://prove2.me/theorems/a5c9c575-6e31-59e7-9490-71a4d472cd05
-- title:
--   Dual Side: cup11 res eval H1
-- statement:
--   The Dual Side construction uses the cup11 res eval H1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedDualEvalBidualApply.lean#L95-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedDualEvalBidualApply.lean#L95-L107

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
variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] [Module R M]
variable [TopologicalSpace R] [DiscreteTopology R] [TopologicalSpace M] [DiscreteTopology M]
variable {D : Type*} [Group D] [TopologicalSpace D]

theorem GlobalTheory.DualSide.cup11_res_evalH1 [TopologicalSpace Γ] (χ : Γ →* Rˣ) (rho : Representation R Γ M)
    (φ : D →* Γ) (hφ : Continuous φ) (h : ContAction (rho.comp φ))
    (h' : ContAction ((twDual χ rho).comp φ)) (x : H1 rho) (y : H1 ((twDual χ rho).comp φ)) :
    cupH1H1TwistedDual χ (twDual χ rho) φ h' (resH1 (twDual χ (twDual χ rho)) φ hφ (evalH1 χ rho x)) y =
      -cupH1H1TwistedDual χ rho φ h y (resH1 rho φ hφ x) := by sorry
