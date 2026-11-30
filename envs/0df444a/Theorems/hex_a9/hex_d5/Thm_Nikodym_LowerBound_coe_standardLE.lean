-- Prove2me | Theorems.hex_a9.hex_d5.Thm_Nikodym_LowerBound_coe_standardLE
-- name    : Nikodym.LowerBound.coe_standardLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:18:52.136484+00:00
-- url     : https://prove2.me/theorems/a9d56d4e-1a1d-5ea7-a204-98983609579f
-- title:
--   Lower Bound: coe standard LE
-- statement:
--   Blueprint H01: `standardLE I t` as a set.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L246-L249
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L246-L249

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.coe_standardLE (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    (↑(standardLE I t) : Set (Fin d →₀ ℕ)) = {α ∈ standardExponents I | α.degree ≤ t} := by sorry
