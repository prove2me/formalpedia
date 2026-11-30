-- Prove2me | Theorems.hex_8c.hex_4c.Thm_Nikodym_LowerBound_mem_leadingExponents
-- name    : Nikodym.LowerBound.mem_leadingExponents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:16:21.318235+00:00
-- url     : https://prove2.me/theorems/8c4c9cc8-1df3-52bc-8000-c798dc670f61
-- title:
--   Lower Bound: mem leading Exponents
-- statement:
--   Blueprint H01: membership in `leadingExponents I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L66-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L66-L68

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.mem_leadingExponents {α : Fin d →₀ ℕ} :
    α ∈ leadingExponents I ↔ ∃ f ∈ I, f ≠ 0 ∧ degLex.degree f = α := by sorry
