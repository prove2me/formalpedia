-- Prove2me | Theorems.hex_b5.hex_cd.Thm_GlobalTheory_T_indicator_coset_scaledIntegral_eq_restrictedProduct
-- name    : GlobalTheory.T.indicator_coset_scaledIntegral_eq_restrictedProduct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:14:39.173324+00:00
-- url     : https://prove2.me/theorems/b5cd779d-1e4e-58a5-a9f5-acb84a9fcd77
-- title:
--   T: indicator coset scaled Integral eq restricted Product
-- statement:
--   The T construction uses the indicator coset scaled Integral eq restricted Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorCosetScaledIntegralEqRestrictedProductStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorCosetScaledIntegralEqRestrictedProductStatement.lean#L10-L15

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorCosetScaledIntegralEqRestrictedProduct
import Mathlib
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_47.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorCosetScaledIntegralEqRestrictedProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.EvAdm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.indicator_coset_scaledIntegral_eq_restrictedProduct : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F) (r : κ → FiniteAdeleRing (𝓞 F) F), a ≠ 0 →
    ∃ φ : ∀ v : HeightOneSpectrum (𝓞 F), (κ → Fv F v) → ℂ, (∀ v, φ v ∈ GlobalTheory.WeilM.SB (κ → Fv F v)) ∧
      (∀ᶠ v in cofinite, φ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) ∧
      ∀ y : κ → FiniteAdeleRing (𝓞 F) F, Set.indicator {y | y - r ∈ scaledInt F κ a} (fun _ => (1 : ℂ)) y =
        ∏ᶠ v, φ v fun i => evalV F v (y i) := by sorry
