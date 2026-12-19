-- Prove2me | Theorems.hex_66.hex_60.Thm_GlobalTheory_InertiaFixedValue_valuation_eq_zpow_of_fixed
-- name    : GlobalTheory.InertiaFixedValue.valuation_eq_zpow_of_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T15:13:59.066773+00:00
-- url     : https://prove2.me/theorems/666005a5-2e49-5acf-8626-24714913b60c
-- title:
--   Inertia Fixed Value: valuation eq zpow of fixed
-- statement:
--   The Inertia Fixed Value construction uses the valuation eq zpow of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixedValuationEqZpowPrimeRatAlgClosure.lean#L102-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixedValuationEqZpowPrimeRatAlgClosure.lean#L102-L143

import Mathlib
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_bb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingFixedFieldInertia
import Definitions.hex_70.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOfValuationRingFixedFieldInertia
import Definitions.hex_58.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1d.hex_5a.Thm_Formalism_HC_Der_inertia

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
open GlobalTheory GlobalTheory.InertiaFixedValue
open GlobalTheory.Published.AbVarRed IsLocalRing

theorem GlobalTheory.InertiaFixedValue.valuation_eq_zpow_of_fixed {R K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] (V : ValuationSubring Ω) (hV : IsAbove R K V.toSubring) {π : R} (hπ : Irreducible π)
    {c : Ω} (hc0 : c ≠ 0) (hc : c ∈ IntermediateField.fixedField (inertia K V)) :
    ∃ k : ℤ, V.valuation c = V.valuation (algebraMap K Ω (algebraMap R K π)) ^ k := by sorry
