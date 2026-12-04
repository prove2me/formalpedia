-- Prove2me | Theorems.hex_59.hex_5c.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_scalarLowerBound_iff
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.scalarLowerBound_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:38.444483+00:00
-- url     : https://prove2.me/theorems/595c1275-0155-5630-a9f5-19c37a52c1e5
-- title:
--   Dual Matrix Metric Means: scalar Lower Bound iff
-- statement:
--   The Dual Matrix Metric Means construction uses the scalar Lower Bound iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L192-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L192-L202

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}

theorem GlobalTheory.Proof.DualMatrixMetricMeans.scalarLowerBound_iff [IsTotallyComplex K] (hW : Df.WF) (S : IndefRows Df) (C f m N L La : ℝ) :
    ScalarLowerBound hW S C f m N L La ↔
      C * f * m * N ^ 2 * La ≤ 3 * C * f * m * N ^ 2 * L ∧ ∀ v, -(C * f * m * N ^ 2 * La) ≤ lamMin hW S v := by sorry
