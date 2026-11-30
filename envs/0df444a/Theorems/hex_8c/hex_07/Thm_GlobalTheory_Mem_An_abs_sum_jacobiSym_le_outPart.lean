-- Prove2me | Theorems.hex_8c.hex_07.Thm_GlobalTheory_Mem_An_abs_sum_jacobiSym_le_outPart
-- name    : GlobalTheory.Mem.An.abs_sum_jacobiSym_le_outPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:46:48.90006+00:00
-- url     : https://prove2.me/theorems/8c0712a4-a354-5a83-9dd2-6d7d7635a93b
-- title:
--   An: abs sum jacobi Sym le out Part
-- statement:
--   The An construction uses the abs sum jacobi Sym le out Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplicativeWeightPrimeSum.lean#L51-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplicativeWeightPrimeSum.lean#L51-L76

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_ef.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacobiSymEqOfModEqFourMul
import Definitions.hex_9b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InPartMulOutPartMulSq
import Definitions.hex_76.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSqCardPrimeFactorsOutPart
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptionalStatement
import Definitions.hex_39.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
open Formalism.HermitianLattices.GL2PrimeSums Formalism.HermitianLattices.GL2a2

theorem GlobalTheory.Mem.An.abs_sum_jacobiSym_le_outPart (m₀ a₀ m : ℕ) (S : Finset ℕ) (h8 : 8 ∣ m₀) (hm : 0 < m)
    (hS : ∀ q ∈ S, q % 4 = 3 ∧ q ≡ a₀ [MOD m₀] ∧ Nat.Coprime m q) :
    |∑ q ∈ S, (jacobiSym (m : ℤ) q : ℝ)| ≤ |∑ q ∈ S, (jacobiSym (q : ℤ) (outPart m₀ m) : ℝ)| := by sorry
