-- Prove2me | Theorems.hex_d4.hex_a6.Thm_GlobalTheory_T_iwasawa_quotient_integral_formula
-- name    : GlobalTheory.T.iwasawa_quotient_integral_formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:41:09.028604+00:00
-- url     : https://prove2.me/theorems/d4a6d0e2-6ff7-50f7-abcf-63f15bb10daa
-- title:
--   T: iwasawa quotient integral formula
-- statement:
--   The T construction uses the iwasawa quotient integral formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaQuotientIntegralFormulaStatement.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaQuotientIntegralFormulaStatement.lean#L7-L15

import Mathlib
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaQuotientIntegralFormula
import Mathlib
import Definitions.hex_3e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaQuotientIntegralFormulaStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_quotient_integral_formula : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure K) (δ : P → ℝ≥0) (U : G → ℝ≥0∞),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure → μK.IsHaarMeasure →
    (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) → Measurable U → (∀ g : G, U g ≠ 0 ∧ U g ≠ ∞) →
    (∀ (p : P) (g : G), U ((p : G) * g) = (δ p : ℝ≥0∞) * U g) → (∀ p : P, (p : G) ∈ K → δ p = 1) →
    ∀ Φ : G → ℝ≥0∞, (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
    AEMeasurable (fun k : K => Φ (k : G)) μK → AEMeasurable Φ μG := by sorry
