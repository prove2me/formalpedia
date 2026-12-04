-- Prove2me | Theorems.hex_a7.hex_7e.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_frame_gram
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.frame_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:55:10.750152+00:00
-- url     : https://prove2.me/theorems/a77e1bd9-2795-53c4-be29-cba1eb00acf1
-- title:
--   Dual Matrix Metric Means: frame gram
-- statement:
--   The Dual Matrix Metric Means construction uses the frame gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L31-L34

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

theorem GlobalTheory.Proof.DualMatrixMetricMeans.frame_gram {n : Type} [Fintype n] [DecidableEq n] (X G : Matrix n n ℂ) (hX : IsUnit X.det)
    (h : (X⁻¹)ᴴ * X⁻¹ = G) : X * Xᴴ = G⁻¹ := by sorry
