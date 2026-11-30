-- Prove2me | Theorems.hex_b1.hex_22.Thm_Nikodym_LowerBound_linearIndependent_standard
-- name    : Nikodym.LowerBound.linearIndependent_standard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:17:36.269444+00:00
-- url     : https://prove2.me/theorems/b122b6f8-24c1-50c0-91f5-032b0af1fae8
-- title:
--   Lower Bound: linear Independent standard
-- statement:
--   Blueprint H01: the classes of the standard monomials are linearly independent in `P_d ⧸ I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L206-L230
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L206-L230

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.linearIndependent_standard (I : Ideal (MvPolynomial (Fin d) K)) :
    LinearIndependent K
      (fun α : standardExponents I ↦ Ideal.Quotient.mk I (monomial (α : Fin d →₀ ℕ) (1 : K))) := by sorry
