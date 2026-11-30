-- Prove2me | Theorems.hex_92.hex_30.Thm_QEC_Coding_BDL26IncomingRowsExecution_rowStateEventQuery_cost_le
-- name    : QEC.Coding.BDL26IncomingRowsExecution.rowStateEventQuery_cost_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T06:59:21.988871+00:00
-- url     : https://prove2.me/theorems/92309930-5f68-41b9-b0c5-93e235dcd571
-- title:
--   BDL26 Incoming Rows Execution: row State Event Query cost le
-- statement:
--   The BDL26 Incoming Rows Execution construction uses the row State Event Query cost le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L522-L525
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L522-L525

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

theorem QEC.Coding.BDL26IncomingRowsExecution.rowStateEventQuery_cost_le (P : TannerSquarePresentation) (I : StateRows P)
    (r lambda : ℝ) (K : ℕ) (e : Event P (statePoints I) r) (R : StateRows P) :
    (rowStateEventQuery P I r lambda K e R).2 ≤
      accessMultiplier I*(stateEventQuery P (statePoints I) r lambda K e R).2 := by sorry
