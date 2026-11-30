-- Prove2me | Theorems.hex_9f.hex_6a.Thm_GlobalTheory_GaugeConst_mem_lieJ
-- name    : GlobalTheory.GaugeConst.mem_lieJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:38:09.875035+00:00
-- url     : https://prove2.me/theorems/9f6a0bbd-3f14-5571-9faa-a658bd578d86
-- title:
--   Gauge Const: mem lie J
-- statement:
--   The Gauge Const construction uses the mem lie J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLimitOfChart.lean#L154-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLimitOfChart.lean#L154-L155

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
variable {n : ℕ}

theorem GlobalTheory.GaugeConst.mem_lieJ {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ lieJ ε ↔ Xᴴ * Jm ε + Jm ε * X = 0 := by sorry
