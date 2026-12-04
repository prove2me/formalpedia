-- Prove2me | Theorems.hex_8e.hex_a9.Thm_GlobalTheory_TameQuot_eq_zero_of_cup_product_injective
-- name    : GlobalTheory.TameQuot.eq_zero_of_cup_product_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:47:34.015707+00:00
-- url     : https://prove2.me/theorems/8ea9bccd-33e5-5a6b-85b2-47ee844b25f2
-- title:
--   Tame Quot: eq zero of cup product injective
-- statement:
--   The Tame Quot construction uses the eq zero of cup product injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L662-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L662-L685

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false

theorem GlobalTheory.TameQuot.eq_zero_of_cup_product_injective {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (χ : Γ →* Rˣ) (hχ : ∀ g, χ g = 1) (hc)
    (hinj : Function.Injective (cupH1H1TwistedDual χ (Representation.trivial R Γ R) (MonoidHom.id _) hc).flip)
    (a : Z1 (Representation.trivial R Γ R))
    (h : ∀ y : Z1 (Representation.trivial R Γ R), ∃ c : Γ → R, Continuous c ∧
      ∀ g k, c k - c (g * k) + c g = y.1 g * a.1 k) (g : Γ) : a.1 g = 0 := by sorry
