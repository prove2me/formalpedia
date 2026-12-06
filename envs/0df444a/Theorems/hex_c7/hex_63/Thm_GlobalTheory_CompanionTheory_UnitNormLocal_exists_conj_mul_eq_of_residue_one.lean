-- Prove2me | Theorems.hex_c7.hex_63.Thm_GlobalTheory_CompanionTheory_UnitNormLocal_exists_conj_mul_eq_of_residue_one
-- name    : GlobalTheory.CompanionTheory.UnitNormLocal.exists_conj_mul_eq_of_residue_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:47:36.006476+00:00
-- url     : https://prove2.me/theorems/c76332e3-a0f2-534d-a27e-fb8f7c952a14
-- title:
--   Unit Norm Local: exists conj mul eq of residue one
-- statement:
--   The Unit Norm Local construction uses the exists conj mul eq of residue one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneUnitHilbertNinety.lean#L16-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneUnitHilbertNinety.lean#L16-L84

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_46.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjMulEq
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_64.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneUnitHilbertNinety
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNormLocal
open IsLocalRing

theorem GlobalTheory.CompanionTheory.UnitNormLocal.exists_conj_mul_eq_of_residue_one {R : Type} [CommRing R] [HenselianLocalRing R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (x₀ : R) (hx : IsUnit (σ x₀ - x₀)) (a : R)
    (ha : a ∈ maximalIdeal R) (hfix : σ a = a) :
    ∃ s : R, σ s * s = 1 + a := by sorry
