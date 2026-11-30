-- Prove2me | Theorems.hex_bd.hex_e8.Thm_GlobalTheory_Harm_coeffForm_comm
-- name    : GlobalTheory.Harm.coeffForm_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:29:12.600116+00:00
-- url     : https://prove2.me/theorems/bde8e914-29af-5763-a611-4d3b170c8b6c
-- title:
--   Harm: coeff Form comm
-- statement:
--   The Harm construction uses the coeff Form comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RowHighestLeSpanColWordComplex.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RowHighestLeSpanColWordComplex.lean#L40-L49

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]

theorem GlobalTheory.Harm.coeffForm_comm (φ : K →ₗ[F] F) (L : MvPolynomial σ F →ₗ[F] MvPolynomial σ F)
    (L' : MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (h : ∀ Q, MvPolynomial.map (algebraMap F K) (L Q) = L' (MvPolynomial.map (algebraMap F K) Q))
    (P : MvPolynomial σ K) : coeffForm φ (L' P) = L (coeffForm φ P) := by sorry
