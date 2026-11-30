-- Prove2me | Theorems.hex_6a.hex_5c.Thm_Nikodym_LowerBound_restrictionSpace_eq_span_standardLE
-- name    : Nikodym.LowerBound.restrictionSpace_eq_span_standardLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:19:42.316659+00:00
-- url     : https://prove2.me/theorems/6a5c2e9a-eb88-5d36-9f58-9bf8f9855e8f
-- title:
--   Lower Bound: restriction Space eq span standard LE
-- statement:
--   Blueprint H01: `V_I(t)` is spanned by the classes of the standard monomials of degree at most
--   `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L253-L264
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L253-L264

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.restrictionSpace_eq_span_standardLE (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    restrictionSpace I t = Submodule.span K
      ((fun α ↦ Ideal.Quotient.mk I (monomial α (1 : K))) '' ↑(standardLE I t)) := by sorry
