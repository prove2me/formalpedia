-- Prove2me | Theorems.hex_b0.hex_fa.Thm_GlobalTheory_GaugeConst_tendsto_scaled
-- name    : GlobalTheory.GaugeConst.tendsto_scaled
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:20.578139+00:00
-- url     : https://prove2.me/theorems/b0fae9fc-4df7-549c-9fcd-6f500bad81fe
-- title:
--   Gauge Const: tendsto scaled
-- statement:
--   The Gauge Const construction uses the tendsto scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLimitOfChart.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLimitOfChart.lean#L25-L32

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

theorem GlobalTheory.GaugeConst.tendsto_scaled {h : ℝ → ℝ} {d : ℕ} {L s : ℝ} (hs : 0 < s)
    (hh : Tendsto (fun r => h r / r ^ d) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => h (s * r) / r ^ d) (𝓝[>] 0) (𝓝 (s ^ d * L)) := by sorry
