-- Prove2me | Theorems.hex_60.hex_ad.Thm_Nikodym_LowerBound_mem_standardLE
-- name    : Nikodym.LowerBound.mem_standardLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:50:01.211414+00:00
-- url     : https://prove2.me/theorems/60ad7bae-b859-5e7d-9339-1a5dc3c41022
-- title:
--   Lower Bound: mem standard LE
-- statement:
--   Blueprint H01: membership in `standardLE I t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L240-L243
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L240-L243

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.mem_standardLE {t : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ standardLE I t ↔ α ∈ standardExponents I ∧ α.degree ≤ t := by sorry
