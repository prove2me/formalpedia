-- Prove2me | Theorems.hex_b4.hex_6b.Thm_GlobalTheory_kroneckerTwo_neg_eq_jacobiSym_two
-- name    : GlobalTheory.kroneckerTwo_neg_eq_jacobiSym_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:37:08.222129+00:00
-- url     : https://prove2.me/theorems/b46b56aa-280c-5710-9ba6-4fd6fe4742c1
-- title:
--   Global Theory: kronecker Two neg eq jacobi Sym two
-- statement:
--   The Global Theory construction uses the kronecker Two neg eq jacobi Sym two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KroneckerTwoNegEqJacobiSymTwo.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KroneckerTwoNegEqJacobiSymTwo.lean#L13-L18

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_d2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacobiSymNegEqOfThreeModFour
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory

theorem GlobalTheory.kroneckerTwo_neg_eq_jacobiSym_two (q : ℕ) (hq : q % 4 = 3) :
    GlobalTheoryTheory.kron2 (-(q : ℤ)) = jacobiSym 2 q := by sorry
