-- Prove2me | Theorems.hex_4b.hex_be.Thm_GlobalTheory_T_exists_weight_bruhat_fundamental_domain_centralizer
-- name    : GlobalTheory.T.exists_weight_bruhat_fundamental_domain_centralizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:30:03.496698+00:00
-- url     : https://prove2.me/theorems/4bbe054b-6897-5a9f-9d31-2da181044b32
-- title:
--   T: exists weight bruhat fundamental domain centralizer
-- statement:
--   The T construction uses the exists weight bruhat fundamental domain centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsWeightBruhatFundamentalDomainCentralizerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsWeightBruhatFundamentalDomainCentralizerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeightBruhatFundamentalDomainCentralizer
import Mathlib
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_65.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeightBruhatFundamentalDomainCentralizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_weight_bruhat_fundamental_domain_centralizer : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [DiscreteTopology Γ] (γ : H), IsMulCommutative (cent γ) → ∀ (μ : Measure H) [μ.IsHaarMeasure] (dt : Measure (cent γ)) [dt.IsHaarMeasure] (𝓣 : Set (cent γ)), IsFundamentalDomain (Γ.subgroupOf (cent γ)) 𝓣 dt → ∃ α : H → ℝ≥0∞, Measurable α ∧ (∀ y, ∑' h : Γ.subgroupOf (cent γ), α (((h : cent γ) : H) * y) = 1) ∧ ∀ ψ : H → ℝ≥0∞, Measurable ψ → LeftInv (cent γ) ψ → ∫⁻ y, α y * ψ y ∂μ = dt 𝓣 * ∫⁻ q, descend (cent γ) ψ q ∂(quotMeas (cent γ) dt μ) := by sorry
