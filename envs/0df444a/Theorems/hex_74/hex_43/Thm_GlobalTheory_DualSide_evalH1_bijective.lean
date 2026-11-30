-- Prove2me | Theorems.hex_74.hex_43.Thm_GlobalTheory_DualSide_evalH1_bijective
-- name    : GlobalTheory.DualSide.evalH1_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:34.671867+00:00
-- url     : https://prove2.me/theorems/7443bee0-2a2e-56ad-8a39-ce230a9df427
-- title:
--   Dual Side: eval H1 bijective
-- statement:
--   The Dual Side construction uses the eval H1 bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedDualEvalBidualApply.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedDualEvalBidualApply.lean#L111-L117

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

theorem GlobalTheory.DualSide.evalH1_bijective {n : ℕ} [NeZero n] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {M : Type}
    [AddCommGroup M] [Module (ZMod n) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    (χ : Γ →* (ZMod n)ˣ) (rho : Representation (ZMod n) Γ M) :
    Function.Bijective (evalH1 χ rho) := by sorry
