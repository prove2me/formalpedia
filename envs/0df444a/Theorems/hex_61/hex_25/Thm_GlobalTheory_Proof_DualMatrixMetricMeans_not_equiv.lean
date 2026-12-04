-- Prove2me | Theorems.hex_61.hex_25.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_not_equiv
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.not_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:27.200217+00:00
-- url     : https://prove2.me/theorems/61256c8c-37fd-58ad-801f-f2f2f3b4a880
-- title:
--   Dual Matrix Metric Means: not equiv
-- statement:
--   The Dual Matrix Metric Means construction uses the not equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L356-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L356-L398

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

theorem GlobalTheory.Proof.DualMatrixMetricMeans.not_equiv [IsTotallyComplex K] (hW : Df.WF) (S : IndefRows Df) (O : FunData K Df)
    (XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ)
    (vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K))
    (E : Type) [Field E] [NumberField E] [IsCMField E]
    (hl : LinTie O XM vm) (hf : O.f = numF E) (hm : O.m = Fintype.card Bs.J) (hm0 : 0 < O.m) (hT : TestMap Df XM vm) :
    ∃ C x ε : ℝ, 0 < C ∧ 1 ≤ x ∧ LeafIP S.toIndefData O C (numB x ε) ∧
      ∀ S0 e, ¬ MeanBounds C hW S XM vm E S0 e O.k O.tt x ε := by sorry
