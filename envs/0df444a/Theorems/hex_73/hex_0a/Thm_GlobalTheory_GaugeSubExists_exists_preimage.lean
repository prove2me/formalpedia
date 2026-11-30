-- Prove2me | Theorems.hex_73.hex_0a.Thm_GlobalTheory_GaugeSubExists_exists_preimage
-- name    : GlobalTheory.GaugeSubExists.exists_preimage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:46:33.638164+00:00
-- url     : https://prove2.me/theorems/730a1ecc-a541-562f-86e6-8d3a1b75c393
-- title:
--   Gauge Sub Exists: exists preimage
-- statement:
--   The Gauge Sub Exists construction uses the exists preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra.lean#L73-L93

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_5a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubExists
open GlobalTheory.GaugeConst
variable {n : ℕ}

theorem GlobalTheory.GaugeSubExists.exists_preimage {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (A : Submodule ℝ M) {f : M → M} (hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ M) 0)
    (h0 : f 0 = 0) (hA : ∀ X ∈ A, f X ∈ A) {W : Set M} (hW : W ∈ 𝓝 (0 : M)) :
    ∀ᶠ a : A in 𝓝 0, ∃ Y ∈ A, Y ∈ W ∧ f Y = a.1 := by sorry
