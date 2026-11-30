-- Prove2me | Theorems.hex_7f.hex_6c.Thm_QEC_Coding_BDL26IncomingRowsExecution_rowStepQuery_cost_labels
-- name    : QEC.Coding.BDL26IncomingRowsExecution.rowStepQuery_cost_labels
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:22:46.520195+00:00
-- url     : https://prove2.me/theorems/7f6cadb2-c806-4e67-a93b-39a94a149cab
-- title:
--   BDL26 Incoming Rows Execution: row Step Query cost labels
-- statement:
--   The BDL26 Incoming Rows Execution construction uses the row Step Query cost labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1036-L1049
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1036-L1049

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

theorem QEC.Coding.BDL26IncomingRowsExecution.rowStepQuery_cost_labels (P : TannerSquarePresentation) (I : StateRows P)
    (r lambda : ℝ) (K : ℕ) (events : List (Event P (statePoints I) r))
    (T : Table (X := fun _ : Vertex P => Space)) (R : StateRows P)
    (hR : R.map Prod.fst=vertexInputList P) :
    (rowStepQuery P I r lambda K events T R).2=
      (rowScanQuery P I r lambda K events R).2+
        match (rowScanQuery P I r lambda K events R).1.map (eventToMaster P (statePoints I) r) with
        | none => 0
        | some e => countedMasterRefreshCost P e := by sorry
