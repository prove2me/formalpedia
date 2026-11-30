-- Prove2me | Theorems.hex_73.hex_1b.Thm_GlobalTheory_product_bound_of_factor_bounds
-- name    : GlobalTheory.product_bound_of_factor_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:58.236007+00:00
-- url     : https://prove2.me/theorems/731b083b-014c-45d5-887e-a53278d8ff28
-- title:
--   Global Theory: product bound of factor bounds
-- statement:
--   The Global Theory construction uses the product bound of factor bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientIntegralEquivariantComplex.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientIntegralEquivariantComplex.lean#L7-L26

import Mathlib
import Definitions.hex_df.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientIntegralEquivariantComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory

theorem GlobalTheory.product_bound_of_factor_bounds {G : Type} [Group G] (P : Subgroup G) {X : Type} [MeasurableSpace X] (μ : Measure X) (a : X → G) (δ : P → ℝ≥0)
    (H : ∀ Φ : G → ℝ≥0∞, (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
      (∀ g : G, AEMeasurable (fun x => Φ (a x * g)) μ) → ∀ g : G, ∫⁻ x, Φ (a x * g) ∂μ = ∫⁻ x, Φ (a x) ∂μ)
    (f : G → ℝ) (hint : ∀ g : G, Integrable (fun x => f (a x * g)) μ)
    (heq : ∀ (p : P) (g : G), f ((p : G) * g) = (δ p : ℝ) * f g) (g : G) :
    ∫ x, f (a x * g) ∂μ = ∫ x, f (a x) ∂μ := by sorry
