-- Prove2me | Theorems.hex_ad.hex_3a.Thm_GlobalTheory_Harm_coeffForm_mem_rowHighest
-- name    : GlobalTheory.Harm.coeffForm_mem_rowHighest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:29:15.548049+00:00
-- url     : https://prove2.me/theorems/ad3aaa97-71d7-5b55-8e70-483c86676cef
-- title:
--   Harm: coeff Form mem row Highest
-- statement:
--   The Harm construction uses the coeff Form mem row Highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RowHighestLeSpanColWordComplex.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/RowHighestLeSpanColWordComplex.lean#L88-L98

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
variable {T κ : Type*} [Fintype κ] {p q : ℕ}

theorem GlobalTheory.Harm.coeffForm_mem_rowHighest (φ : K →ₗ[F] F) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
    {P : Poly K T p q κ} (hP : P ∈ rowHighest K c c') : coeffForm φ P ∈ rowHighest F c c' := by sorry
