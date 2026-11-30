-- Prove2me | Theorems.hex_8a.hex_b3.Thm_QEC_Coding_BDL26NativeGeometricExecutionCost_native_operation_cost_integrable
-- name    : QEC.Coding.BDL26NativeGeometricExecutionCost.native_operation_cost_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T10:13:41.926536+00:00
-- url     : https://prove2.me/theorems/8ab3af96-c9d0-4209-ab42-43ccea81e221
-- title:
--   BDL26 Native Geometric Execution Cost: native operation cost integrable
-- statement:
--   Finite expected operations imply integrability of this actual cost's real
--   value; nontermination remains infinite in the underlying extended cost.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeGeometricExecutionCost.lean#L913-L921
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeGeometricExecutionCost.lean#L913-L921

import Definitions.hex_ef.hex_6a.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricScanCost
import Definitions.hex_97.hex_91.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricExecution
import Definitions.hex_93.hex_20.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedCostMeasurability
import Definitions.hex_1c.hex_81.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ExpectedOperationCost
import Definitions.hex_64.hex_1c.Def_QEC_Coding_ProbabilisticConstruction_Resampling_StrictSlackMoments
import Definitions.hex_8d.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricExecutionCost
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26NativeGeometricExecutionCost
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26BoundedValence
open BDL26ReplacementEmbedding BDL26TannerLocalRegularity
open BDL26RandomPerturbation BDL26KeyedGeometric BDL26KeyedGeometricExecution
open BDL26NativeKeyExecutionBridge BDL26NativeGeometricExecution
open BDL26NativeGeometricScanCost
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
open scoped Classical BigOperators ENNReal

theorem QEC.Coding.BDL26NativeGeometricExecutionCost.native_operation_cost_integrable (S : OddScale) (n : ℕ)
    (J : Vertex (Presentation S n) → Space) {L : ℝ} (p : GeometricParameters L)
    (hJ : IsBoundedDensityLocalMap (Presentation S n) J p.t) :
    Integrable (fun T => (nativeOperationCost S n J (radius_nonneg p) p.lambda
      ((6*p.m+2)*p.lambda) T).toReal) (nativeTableMeasure S n p) := by sorry
