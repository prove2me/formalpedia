-- Prove2me | Theorems.hex_88.hex_c1.Thm_QEC_Coding_BDL26IncomingRowsExecution_rowStateEventQuery_correct
-- name    : QEC.Coding.BDL26IncomingRowsExecution.rowStateEventQuery_correct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T07:22:19.387043+00:00
-- url     : https://prove2.me/theorems/88c1c26b-def7-46a6-829d-9c9ef531b29f
-- title:
--   BDL26 Incoming Rows Execution: row State Event Query correct
-- statement:
--   The BDL26 Incoming Rows Execution construction uses the row State Event Query correct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1415-L1421
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1415-L1421

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26IncomingRowsExecution
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26BoundedValence BDL26TannerLocalRegularity
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
attribute [local instance] BDL26RandomPerturbation.countedLabelListMeasurable
  BDL26RandomPerturbation.countedLabelListSingleton

theorem QEC.Coding.BDL26IncomingRowsExecution.rowStateEventQuery_correct (P : TannerSquarePresentation) (I : StateRows P)
    (r lambda : ℝ) (K : ℕ) (e : Event P (statePoints I) r) (R : StateRows P) :
    (rowStateEventQuery P I r lambda K e R).1=true ↔
      statePoints R ∈ localEvent (X := fun _ : Vertex P => Space)
        (eventSupport P (statePoints I) r) (eventBad P (statePoints I) r lambda K) e := by sorry
