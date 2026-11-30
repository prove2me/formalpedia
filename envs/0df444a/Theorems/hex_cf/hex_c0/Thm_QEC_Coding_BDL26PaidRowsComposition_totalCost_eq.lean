-- Prove2me | Theorems.hex_cf.hex_c0.Thm_QEC_Coding_BDL26PaidRowsComposition_totalCost_eq
-- name    : QEC.Coding.BDL26PaidRowsComposition.totalCost_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T03:28:22.020816+00:00
-- url     : https://prove2.me/theorems/cfc0bf9f-e8e9-42b7-9fa0-7788dd85125c
-- title:
--   BDL26 Paid Rows Composition: total Cost eq
-- statement:
--   Actual execution refinement precedes every polynomial or integral bound.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L149-L158
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L149-L158

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PaidRowsComposition
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26ReplacementMaterialization BDL26IncomingRowsExecution
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26PaidRowsComposition.totalCost_eq {L : ℝ} (p : GeometricParameters L) (N : ℕ) (z : Experiment p N) :
    totalCost p N z = rowTotalCost p N z+
      ((totalMaterializationCost p N z+transferTotal p N : ℕ) : ℝ≥0∞) := by sorry
