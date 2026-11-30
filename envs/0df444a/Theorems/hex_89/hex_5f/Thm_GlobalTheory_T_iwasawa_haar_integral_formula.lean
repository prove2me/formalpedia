-- Prove2me | Theorems.hex_89.hex_5f.Thm_GlobalTheory_T_iwasawa_haar_integral_formula
-- name    : GlobalTheory.T.iwasawa_haar_integral_formula
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:13:03.317139+00:00
-- url     : https://prove2.me/theorems/895f4bc6-81d5-5c89-81b6-91ef01733d54
-- title:
--   T: iwasawa haar integral formula
-- statement:
--   The T construction uses the iwasawa haar integral formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaHaarIntegralFormulaStatement.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaHaarIntegralFormulaStatement.lean#L7-L16

import Mathlib
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHaarIntegralFormula
import Mathlib
import Definitions.hex_56.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHaarIntegralFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_haar_integral_formula : ∀ (G Kt : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group Kt] [TopologicalSpace Kt]
    [IsTopologicalGroup Kt] [CompactSpace Kt] [T2Space Kt] [MeasurableSpace Kt] [BorelSpace Kt]
    (ι : Kt →* G) (P : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure Kt) (δ : P → ℝ≥0),
    Continuous ι → Function.Injective ι → IsClosed (P : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure →
    μK.IsHaarMeasure → (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k : Kt, g = p * ι k) → ∀ Ψ : G → ℂ,
    (∀ g : G, Integrable (fun k => Ψ (ι k * g)) μK) → (∀ (p : P) (g : G), Ψ (p * g) = (δ p : ℂ) * Ψ g) →
    ∀ g : G, ∫ k, Ψ (ι k * g) ∂μK = ∫ k, Ψ (ι k) ∂μK := by sorry
