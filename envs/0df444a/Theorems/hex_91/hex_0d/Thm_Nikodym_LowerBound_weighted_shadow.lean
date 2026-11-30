-- Prove2me | Theorems.hex_91.hex_0d.Thm_Nikodym_LowerBound_weighted_shadow
-- name    : Nikodym.LowerBound.weighted_shadow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:56:12.913572+00:00
-- url     : https://prove2.me/theorems/910d3433-17c2-583b-bddc-212a09b8910f
-- title:
--   Lower Bound: weighted shadow
-- statement:
--   Blueprint H02: weighted shadow inequality for a divisor-closed monomial set.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Shadow.lean#L141-L158
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Shadow.lean#L141-L158

import Mathlib
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Function
variable {N : ℕ}

theorem Nikodym.LowerBound.weighted_shadow (S : Set (Fin N → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin N → ℕ, (∀ i, β i ≤ α i) → β ∈ S) (t : ℕ) :
    (t + 1) * layerCard S (t + 1) ≤ (t + N) * layerCard S t := by sorry
