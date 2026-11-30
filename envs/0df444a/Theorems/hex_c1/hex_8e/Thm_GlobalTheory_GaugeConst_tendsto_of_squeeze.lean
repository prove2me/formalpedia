-- Prove2me | Theorems.hex_c1.hex_8e.Thm_GlobalTheory_GaugeConst_tendsto_of_squeeze
-- name    : GlobalTheory.GaugeConst.tendsto_of_squeeze
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:20.431721+00:00
-- url     : https://prove2.me/theorems/c18ed129-6846-5698-8afd-f2e8f26ecb73
-- title:
--   Gauge Const: tendsto of squeeze
-- statement:
--   The Gauge Const construction uses the tendsto of squeeze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLimitOfChart.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLimitOfChart.lean#L34-L57

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.GaugeConst

theorem GlobalTheory.GaugeConst.tendsto_of_squeeze {f h : ℝ → ℝ} {d : ℕ} {L : ℝ}
    (hh : Tendsto (fun r => h r / r ^ d) (𝓝[>] 0) (𝓝 L))
    (hs : ∀ κ : ℝ, 1 < κ → ∀ᶠ r in 𝓝[>] (0 : ℝ), h (κ⁻¹ * r) ≤ f r ∧ f r ≤ h (κ * r)) :
    Tendsto (fun r => f r / r ^ d) (𝓝[>] 0) (𝓝 L) := by sorry
