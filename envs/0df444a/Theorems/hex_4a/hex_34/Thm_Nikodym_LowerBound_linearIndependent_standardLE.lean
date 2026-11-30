-- Prove2me | Theorems.hex_4a.hex_34.Thm_Nikodym_LowerBound_linearIndependent_standardLE
-- name    : Nikodym.LowerBound.linearIndependent_standardLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:30.450112+00:00
-- url     : https://prove2.me/theorems/4a34b199-395d-55cc-964b-737ff2a4148b
-- title:
--   Lower Bound: linear Independent standard LE
-- statement:
--   Blueprint H01: the classes of the standard monomials of degree at most `t` are linearly
--   independent.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L268-L274
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L268-L274

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.linearIndependent_standardLE (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    LinearIndependent K
      (fun α : standardLE I t ↦ Ideal.Quotient.mk I (monomial (α : Fin d →₀ ℕ) (1 : K))) := by sorry
