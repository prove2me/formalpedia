-- Prove2me | Theorems.hex_ba.hex_4b.Thm_QEC_Coding_BDL26NativeFiniteComposition_Paid_stopping_refinement
-- name    : QEC.Coding.BDL26NativeFiniteComposition.Paid.stopping_refinement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T12:28:33.119985+00:00
-- url     : https://prove2.me/theorems/ba4b69a6-db14-4514-8b04-d575346254bd
-- title:
--   Paid: stopping refinement
-- statement:
--   The charged stopped-prefix formula is exactly the cost of the finite-fuel
--   program stopped by its first actual no-event branch.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeFiniteComposition.lean#L1242-L1266
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeFiniteComposition.lean#L1242-L1266

import Definitions.hex_80.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeGeometricJointExecution
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Definitions.hex_e4.hex_ce.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeFiniteComposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26NativeFiniteComposition
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26BoundedValence
open BDL26DecodingGraph
open BDL26ReplacementEmbedding BDL26TannerLocalRegularity BDL26RandomPerturbation
open BDL26KeyedGeometric BDL26KeyedGeometricExecution BDL26NativeKeyExecutionBridge
open BDL26NativeGeometricExecution BDL26NativeGeometricExecutionCost
open BDL26NativeGeometricScanCost BDL26NativeGeometricJointExecution
open BDL26ReplacementMaterialization BDL26FiniteEmbeddingExperiment
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators
attribute [local instance] QEC.Coding.BDL26NativeFiniteComposition.labelListMeasurable
attribute [local instance] QEC.Coding.BDL26NativeFiniteComposition.labelListSingleton
attribute [local instance] QEC.Coding.BDL26NativeFiniteComposition.labelListMeasurable QEC.Coding.BDL26NativeFiniteComposition.labelListSingleton
open QEC.Coding.BDL26NativeFiniteComposition.Paid

theorem QEC.Coding.BDL26NativeFiniteComposition.Paid.stopping_refinement (S : OddScale) (n : ℕ) (I : Rows S n)
    {r : ℝ} (hr : 0≤r) (lambda : ℝ) (K : ℕ) (T : NativeTable S n)
    (h : NativeHalts S n (rowMap S n I) hr lambda K T) :
    (stopQ S n I r lambda K T (nativeHaltTime S n (rowMap S n I) hr lambda K T+1)).value =
      ((prefixQ S n I r lambda K T (nativeHaltTime S n (rowMap S n I) hr lambda K T)).value,
        some (emitted S n I hr lambda K T)) ∧
    (stopQ S n I r lambda K T (nativeHaltTime S n (rowMap S n I) hr lambda K T+1)).operations =
      stoppedOperations S n I hr lambda K T := by sorry
