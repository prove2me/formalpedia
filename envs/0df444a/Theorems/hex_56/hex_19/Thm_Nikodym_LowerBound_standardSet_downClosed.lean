-- Prove2me | Theorems.hex_56.hex_19.Thm_Nikodym_LowerBound_standardSet_downClosed
-- name    : Nikodym.LowerBound.standardSet_downClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:04:42.155678+00:00
-- url     : https://prove2.me/theorems/5619326a-00d9-56e3-950c-0167b23abb24
-- title:
--   Lower Bound: standard Set down Closed
-- statement:
--   Blueprint H01: `standardSet I` is closed under taking divisors.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L299-L303
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L299-L303

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.standardSet_downClosed (I : Ideal (MvPolynomial (Fin d) K)) :
    ∀ a ∈ standardSet I, ∀ b : Fin d → ℕ, (∀ i, b i ≤ a i) → b ∈ standardSet I := by sorry
