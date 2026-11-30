-- Prove2me | Theorems.hex_c3.hex_19.Thm_UpperTheory_V_B5_det_mul_quotientByOrderTwo_eq_prod_charEval
-- name    : UpperTheory.V.B5.det_mul_quotientByOrderTwo_eq_prod_charEval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:30.793228+00:00
-- url     : https://prove2.me/theorems/c3195b90-fec4-4ff0-8cdb-71ee26dacc3e
-- title:
--   B5: det mul quotient By Order Two eq prod char Eval
-- statement:
--   The B5 construction uses the det mul quotient By Order Two eq prod char Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/Detprod.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/Detprod.lean#L8-L36

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_2c.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chcard
import Definitions.hex_d2.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_SumCharMulQuotientMatrixEqCharEvalMul
import Definitions.hex_23.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_LinearIndependentCharactersOnQuotientReps
import Definitions.hex_ce.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Detprod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.det_mul_quotientByOrderTwo_eq_prod_charEval :
    ∀ {A : Type} [CommRing A] {Ω : Type} [Field Ω] [Algebra A Ω] {Γ : Type} [CommGroup Γ] [Finite Γ] [HasEnoughRootsOfUnity Ω (Monoid.exponent Γ)] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∀ z : MonoidAlgebra A Γ, algebraMap A Ω (detR c ε z) = ∏ χ : Ch Ω c ε, ev A χ.1 z := by sorry
