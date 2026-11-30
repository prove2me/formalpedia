-- Prove2me | Theorems.hex_63.hex_7d.Thm_QEC_Coding_BDL26CountableEmbeddingExperiment_measurable_prefixStageCost
-- name    : QEC.Coding.BDL26CountableEmbeddingExperiment.measurable_prefixStageCost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:32:41.505578+00:00
-- url     : https://prove2.me/theorems/637d4019-42d1-4175-8370-190b64920866
-- title:
--   BDL26 Countable Embedding Experiment: measurable prefix Stage Cost
-- statement:
--   The BDL26 Countable Embedding Experiment construction uses the measurable prefix Stage Cost property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentCost.lean#L153-L155
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountableExperimentCost.lean#L153-L155

import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CountableEmbeddingExperiment
open Classical MeasureTheory
open BDL26FiniteEmbeddingExperiment BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RandomPerturbation BDL26ReplacementEmbedding
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26CountableEmbeddingExperiment.measurable_prefixStageCost {L : ℝ} (p : GeometricParameters L) (N : ℕ) :
    Measurable (prefixStageCost p N) := by sorry
