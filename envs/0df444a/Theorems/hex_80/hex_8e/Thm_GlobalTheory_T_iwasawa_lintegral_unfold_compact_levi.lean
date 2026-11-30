-- Prove2me | Theorems.hex_80.hex_8e.Thm_GlobalTheory_T_iwasawa_lintegral_unfold_compact_levi
-- name    : GlobalTheory.T.iwasawa_lintegral_unfold_compact_levi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:41:31.855183+00:00
-- url     : https://prove2.me/theorems/808eef6b-61ae-5698-986b-6c0611bebc00
-- title:
--   T: iwasawa lintegral unfold compact levi
-- statement:
--   The T construction uses the iwasawa lintegral unfold compact levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaLintegralUnfoldCompactLeviStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaLintegralUnfoldCompactLeviStatement.lean#L6-L7

import Mathlib
import Definitions.hex_11.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLintegralUnfoldCompactLevi
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLintegralUnfoldCompactLeviStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_lintegral_unfold_compact_levi : ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] (M L : Set G) (μN μM μK νL : Measure G) [SFinite μN] [SFinite μM] [SFinite μK] [SFinite νL] (δ φ ψ : G → ENNReal), Measurable δ → Measurable φ → Measurable ψ → μM Mᶜ = 0 → νL Lᶜ = 0 → (∀ l ∈ L, μM.map (fun g => g * l) = μM) → (∀ l ∈ L, μK.map (fun g => l * g) = μK) → (∀ l ∈ L, ∀ m ∈ M, δ (m * l) = δ m) → νL Set.univ * ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, φ (u * m * k) * ψ k ∂μK ∂μM ∂μN = ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, φ (u * m * k) * ∫⁻ l, ψ (l * k) ∂νL ∂μK ∂μM ∂μN := by sorry
