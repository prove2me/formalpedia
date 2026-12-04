-- Prove2me | Theorems.hex_78.hex_62.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_exists_induced_iff
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.exists_induced_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:05.947304+00:00
-- url     : https://prove2.me/theorems/7862294c-a7ca-571f-9198-880be5e3bb20
-- title:
--   Dual Matrix Metric Means: exists induced iff
-- statement:
--   The Dual Matrix Metric Means construction uses the exists induced iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L125-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L125-L147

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

theorem GlobalTheory.Proof.DualMatrixMetricMeans.exists_induced_iff (hW : Df.WF) {a : ℕ} (M : Matrix (Fin a) (Fin (Df.nV Bs.μ0)) K) :
    (∃ vb : Matrix (Fin a) (Fin (Df.dQ Bs.μ0)) K, vb * Df.Pq Bs.μ0 = M) ↔
      Df.U Bs.μ0 ≤ LinearMap.ker M.mulVecLin := by sorry
