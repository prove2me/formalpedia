-- Prove2me | Theorems.hex_a6.hex_fd.Thm_GlobalTheory_HeckeTate_isUnit_artin_mul_zpow
-- name    : GlobalTheory.HeckeTate.isUnit_artin_mul_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:45:40.171957+00:00
-- url     : https://prove2.me/theorems/a6fdcb4c-4901-5a3a-b6e4-9ed015b2c143
-- title:
--   Hecke Tate: is Unit artin mul zpow
-- statement:
--   The Hecke Tate construction uses the is Unit artin mul zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalArtinUnitOfUniformizer.lean#L21-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalArtinUnitOfUniformizer.lean#L21-L65

import Mathlib
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharZeroAdicCompletion
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_69.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinUnitOfUniformizer
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HeckeTate

theorem GlobalTheory.HeckeTate.isUnit_artin_mul_zpow : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a → ∀ (σ : Weil h) (π u : 𝒪[w.adicCompletion E]),
    Irreducible π → (u : w.adicCompletion E) = (a σ : w.adicCompletion E) * (π : w.adicCompletion E) ^ deg σ →
    IsUnit u := by sorry
