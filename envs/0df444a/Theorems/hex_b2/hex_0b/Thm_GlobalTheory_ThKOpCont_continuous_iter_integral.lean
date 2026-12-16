-- Prove2me | Theorems.hex_b2.hex_0b.Thm_GlobalTheory_ThKOpCont_continuous_iter_integral
-- name    : GlobalTheory.ThKOpCont.continuous_iter_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:14:44.652478+00:00
-- url     : https://prove2.me/theorems/b20bb236-b1e5-5ade-89be-18929d994867
-- title:
--   Th KOp Cont: continuous iter integral
-- statement:
--   The Th KOp Cont construction uses the continuous iter integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralFinite.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralFinite.lean#L24-L53

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAStatement
import Definitions.hex_d5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseASecondStatement
import Definitions.hex_a5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAThirdStatement
import Definitions.hex_55.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAFourthStatement
import Definitions.hex_3d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKOpCont

theorem GlobalTheory.ThKOpCont.continuous_iter_integral {Y Kt L : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [TopologicalSpace Kt] [FirstCountableTopology Kt] [MeasurableSpace Kt] [OpensMeasurableSpace Kt]
    [MeasurableSpace L] {μK : Measure Kt} [IsFiniteMeasure μK] {μ : Measure L}
    (f : Kt → L → Y → ℂ)
    (hy : ∀ k l, Continuous (f k l))
    (hk : ∀ l y, Continuous fun k => f k l y)
    (hl : ∀ k y, AEStronglyMeasurable (fun l => f k l y) μ)
    (hdom : ∀ y₀, ∃ U ∈ 𝓝 y₀, ∃ G : L → ℝ, Integrable G μ ∧ ∀ k l, ∀ y ∈ U, ‖f k l y‖ ≤ G l) :
    Continuous fun y => ∫ k, ∫ l, f k l y ∂μ ∂μK := by sorry
