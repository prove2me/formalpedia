-- Prove2me | Theorems.hex_6f.hex_a8.Thm_GlobalTheory_NMKProd_prod_formula
-- name    : GlobalTheory.NMKProd.prod_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:57:24.101654+00:00
-- url     : https://prove2.me/theorems/6fa8c249-affc-5ae5-926a-4fc291ebd5b2
-- title:
--   NMKProd: prod formula
-- statement:
--   The NMKProd construction uses the prod formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaNMKIntegrationPiProduct.lean#L42-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaNMKIntegrationPiProduct.lean#L42-L101

import Mathlib
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Definitions.hex_ba.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNMKIntegrationPiProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.NMKProd

theorem GlobalTheory.NMKProd.prod_formula : ∀ (ι : Type) [Fintype ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableMul₂ (G i)] (μ μN μM μK : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (μN i)] [∀ i, SigmaFinite (μM i)] [∀ i, SigmaFinite (μK i)] (C c : ι → ENNReal) (δ : ∀ i, G i → ENNReal), (∀ i, C i ≠ 0) → (∀ i, C i ≠ ⊤) → (∀ i, Measurable (δ i)) → (∀ i, ∀ φ : G i → ENNReal, Measurable φ → C i * ∫⁻ g, φ g ∂(μ i) = c i * ∫⁻ u, ∫⁻ m, δ i m * ∫⁻ k, φ (u * m * k) ∂(μK i) ∂(μM i) ∂(μN i)) → ∀ φ : (∀ i, G i) → ENNReal, Measurable φ → (∏ i, C i) * ∫⁻ g, φ g ∂(Measure.pi μ) = (∏ i, c i) * ∫⁻ u, ∫⁻ m, (∏ i, δ i (m i)) * ∫⁻ k, φ (u * m * k) ∂(Measure.pi μK) ∂(Measure.pi μM) ∂(Measure.pi μN) := by sorry
