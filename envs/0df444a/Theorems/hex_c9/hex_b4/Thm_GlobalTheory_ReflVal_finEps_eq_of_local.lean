-- Prove2me | Theorems.hex_c9.hex_b4.Thm_GlobalTheory_ReflVal_finEps_eq_of_local
-- name    : GlobalTheory.ReflVal.finEps_eq_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:48:12.415344+00:00
-- url     : https://prove2.me/theorems/c9b4303d-a2cf-512c-a1f8-0625842ec926
-- title:
--   Refl Val: fin Eps eq of local
-- statement:
--   The Refl Val construction uses the fin Eps eq of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReflectionOfFunctionalEquation.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReflectionOfFunctionalEquation.lean#L47-L65

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_bb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameCharStatement
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEpsilonFactorTameFiniteOrderTwistStatement
import Definitions.hex_72.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNuValuesTwistOnlyRamifiedEqOneStatement
import Definitions.hex_32.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAndNuRamifiedPlaceDegreeOneExponentTwoStatement
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistOnlyRamifiedPlacePrimeResidueDvdNormStatement
import Definitions.hex_d3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReflectionOfFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open GlobalTheory GlobalTheory.ReflVal
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ReflVal.finEps_eq_of_local {K : Type} [Field K] (σ : K →+* ℂ) (P : K → Prop) (h1 : P 1)
    (hmul : ∀ x y, P x → P y → P (x * y)) (χ χ₀ : HChar E) (a a₀ : HeightOneSpectrum (𝓞 E) →₀ ℕ) (s : ℂ)
    (c : HeightOneSpectrum (𝓞 E) → ℂ) (hcf : (Function.mulSupport c).Finite) (hc : ∏ᶠ w, c w = 1)
    (h : ∀ w, ∃ g, P g ∧ locEps χ w (a w) s = σ g * c w * locEps χ₀ w (a₀ w) s) :
    ∃ g, P g ∧ finEps χ a s = σ g * finEps χ₀ a₀ s := by sorry
