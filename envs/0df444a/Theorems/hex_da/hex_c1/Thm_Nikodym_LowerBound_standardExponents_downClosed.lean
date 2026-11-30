-- Prove2me | Theorems.hex_da.hex_c1.Thm_Nikodym_LowerBound_standardExponents_downClosed
-- name    : Nikodym.LowerBound.standardExponents_downClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:16:46.546538+00:00
-- url     : https://prove2.me/theorems/dac1ec56-7476-5298-add6-a888d6a748f5
-- title:
--   Lower Bound: standard Exponents down Closed
-- statement:
--   Blueprint H01: the standard exponents are closed under taking divisors.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L93-L99
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L93-L99

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.standardExponents_downClosed (I : Ideal (MvPolynomial (Fin d) K)) :
    ∀ α ∈ standardExponents I, ∀ β : Fin d →₀ ℕ, (∀ i, β i ≤ α i) → β ∈ standardExponents I := by sorry
