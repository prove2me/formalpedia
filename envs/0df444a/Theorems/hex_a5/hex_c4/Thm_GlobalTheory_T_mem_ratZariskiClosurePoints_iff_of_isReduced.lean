-- Prove2me | Theorems.hex_a5.hex_c4.Thm_GlobalTheory_T_mem_ratZariskiClosurePoints_iff_of_isReduced
-- name    : GlobalTheory.T.mem_ratZariskiClosurePoints_iff_of_isReduced
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:56.890988+00:00
-- url     : https://prove2.me/theorems/a5c40bf6-6999-51f6-8d3b-d5b588f877cc
-- title:
--   T: mem rat Zariski Closure Points iff of is Reduced
-- statement:
--   The T construction uses the mem rat Zariski Closure Points iff of is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRatZariskiClosurePointsIffOfIsReducedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRatZariskiClosurePointsIffOfIsReducedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_94.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRatZariskiClosurePointsIffOfIsReduced
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_05.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRatZariskiClosurePointsIffOfIsReducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_ratZariskiClosurePoints_iff_of_isReduced : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S' : Set (MvPolynomial (ι × ι) ℚ)) (R : Type) [CommRing R] [Algebra ℚ R] (y : Matrix ι ι R), (y ∈ pts {g : Matrix ι ι ℂ | ∀ f ∈ S', ev f g = 0} R → ∀ f ∈ S', ev f y = 0) ∧ (IsReduced R → (∀ f ∈ S', ev f y = 0) → y ∈ pts {g : Matrix ι ι ℂ | ∀ f ∈ S', ev f g = 0} R) := by sorry
