-- Prove2me | Theorems.hex_8a.hex_51.Thm_QEC_Coding_BDL26IncomingRowsExecution_rowTotalCost_infinite_of_nonhalting
-- name    : QEC.Coding.BDL26IncomingRowsExecution.rowTotalCost_infinite_of_nonhalting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:51:30.906288+00:00
-- url     : https://prove2.me/theorems/8a511ce1-c4cc-4b4a-8a68-5c5e6d84e950
-- title:
--   BDL26 Incoming Rows Execution: row Total Cost infinite of nonhalting
-- statement:
--   The BDL26 Incoming Rows Execution construction uses the row Total Cost infinite of nonhalting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1285-L1290
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/IncomingRowsExecution.lean#L1285-L1290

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

theorem QEC.Coding.BDL26IncomingRowsExecution.rowTotalCost_infinite_of_nonhalting {L : ℝ} (p : GeometricParameters L) (N : ℕ)
    (i : Fin N) (z : Experiment p N) (h : ¬stageHalts p N i z) : rowTotalCost p N z=∞ := by sorry
