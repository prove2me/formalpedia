-- Prove2me | Theorems.hex_5a.hex_a0.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_NumTie_sig
-- name    : GlobalTheory.Proof.DualMatrixMetricMeans.NumTie.sig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:09:06.121177+00:00
-- url     : https://prove2.me/theorems/5aa011f4-ae27-5007-9537-280052ba66a1
-- title:
--   Num Tie: sig
-- statement:
--   The Num Tie construction uses the sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L211-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualMatrixMetricMeans.lean#L211-L219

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

theorem GlobalTheory.Proof.DualMatrixMetricMeans.NumTie.sig {O : FunData K Df} {E : Type} [Field E] [NumberField E]
    {S0 : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}
    {e : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → ℕ} {C b : ℝ} (h : NumTie O E S0 e C b) :
    depthSum S0 e = O.Sig0 C b := by sorry
