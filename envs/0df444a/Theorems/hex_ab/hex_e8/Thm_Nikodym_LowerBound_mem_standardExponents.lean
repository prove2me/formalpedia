-- Prove2me | Theorems.hex_ab.hex_e8.Thm_Nikodym_LowerBound_mem_standardExponents
-- name    : Nikodym.LowerBound.mem_standardExponents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:50.859374+00:00
-- url     : https://prove2.me/theorems/abe854cd-2a8a-497e-82a4-85f1a65e60a6
-- title:
--   Lower Bound: mem standard Exponents
-- statement:
--   Blueprint H01: membership in `standardExponents I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L71-L73
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L71-L73

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.mem_standardExponents {α : Fin d →₀ ℕ} :
    α ∈ standardExponents I ↔ α ∉ leadingExponents I := by sorry
