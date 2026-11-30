-- Prove2me | Theorems.hex_87.hex_37.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_tsum_integral_swap
-- name    : GlobalTheory.CompanionTheory.SW.CoefEis.tsum_integral_swap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:48.139122+00:00
-- url     : https://prove2.me/theorems/8737d96b-8c33-5e3a-9fec-e70003d81c70
-- title:
--   Coef Eis: tsum integral swap
-- statement:
--   The Coef Eis construction uses the tsum integral swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchurFunctionSmoothRightInvariant.lean#L13-L39

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefEis

theorem GlobalTheory.CompanionTheory.SW.CoefEis.tsum_integral_swap : ∀ (K X : Type) [Countable K] [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (T : K → X → ℂ) (C : ℝ), (∀ b, AEStronglyMeasurable (T b) μ) → (∀ x, Summable fun b => ‖T b x‖) → (∀ x, ∑' b, ‖T b x‖ ≤ C) → Integrable (fun x => ∑' b, T b x) μ ∧ Summable (fun b => ∫ x, T b x ∂μ) ∧ ∫ x, ∑' b, T b x ∂μ = ∑' b, ∫ x, T b x ∂μ := by sorry
