-- Prove2me | Theorems.hex_71.hex_9c.Thm_GlobalTheory_T_sectionQuotient_holomorphic_measurable
-- name    : GlobalTheory.T.sectionQuotient_holomorphic_measurable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:38.298154+00:00
-- url     : https://prove2.me/theorems/719cc1c9-fc4e-53e9-9538-cb9d75b36b59
-- title:
--   T: section Quotient holomorphic measurable
-- statement:
--   The T construction uses the section Quotient holomorphic measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionQuotientHolomorphicMeasurableStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionQuotientHolomorphicMeasurableStatement.lean#L12-L13

import Mathlib
import Definitions.hex_9c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionQuotientHolomorphicMeasurable
import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_ae.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionQuotientHolomorphicMeasurableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sectionQuotient_holomorphic_measurable : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (la : La) (U Ω : Set Y) (β h : ι → Y → ℂ), IsOpen U → IsOpen Ω → A.IsFrameOn la U β → A.IsSecOn la Ω h → (∀ i y, y ∉ Ω → h i y = 0) → (∀ i, DifferentiableOn ℂ (GlobalTheory.OTY.TwEst.quot A h β ∘ (A.chart i).symm) ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (U ∩ Ω))) ∧ Measurable (GlobalTheory.OTY.TwEst.ext0 U (fun y : U => GlobalTheory.OTY.TwEst.quot A h β y)) ∧ ∀ y ∈ U, h (A.pick y) y = β (A.pick y) y * GlobalTheory.OTY.TwEst.quot A h β y := by sorry
