-- Prove2me | Theorems.hex_cf.hex_c9.Thm_UpperTheory_V_B5_sum_char_mul_quotientMatrix_eq_charEval_mul
-- name    : UpperTheory.V.B5.sum_char_mul_quotientMatrix_eq_charEval_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:15:42.499896+00:00
-- url     : https://prove2.me/theorems/cfc92ad5-7131-5e46-aca1-401234033921
-- title:
--   B5: sum char mul quotient Matrix eq char Eval mul
-- statement:
--   The B5 construction uses the sum char mul quotient Matrix eq char Eval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/SumCharMulQuotientMatrixEqCharEvalMul.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/SumCharMulQuotientMatrixEqCharEvalMul.lean#L19-L29

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_d2.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_SumCharMulQuotientMatrixEqCharEvalMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.sum_char_mul_quotientMatrix_eq_charEval_mul :
    ∀ {A : Type} [CommRing A] {Ω : Type} [Field Ω] [Algebra A Ω] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ∀ (χ : Ch Ω c ε) (z : MonoidAlgebra A Γ) (j : Qc c), ∑ i : Qc c, ((χ.1 (rep i) : Ωˣ) : Ω) * algebraMap A Ω (mat c ε z i j) = ev A χ.1 z * ((χ.1 (rep j) : Ωˣ) : Ω) := by sorry
