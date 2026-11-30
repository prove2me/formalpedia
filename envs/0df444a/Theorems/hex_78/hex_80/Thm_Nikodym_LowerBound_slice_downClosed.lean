-- Prove2me | Theorems.hex_78.hex_80.Thm_Nikodym_LowerBound_slice_downClosed
-- name    : Nikodym.LowerBound.slice_downClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:23:24.724987+00:00
-- url     : https://prove2.me/theorems/7880e1d7-fd7a-5581-9331-883472664298
-- title:
--   Lower Bound: slice down Closed
-- statement:
--   Blueprint A03: slices of a divisor-closed set are divisor-closed.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L150-L157
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L150-L157

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}

theorem Nikodym.LowerBound.slice_downClosed {S : Set (Fin (N + 1) → ℕ)}
    (hS : ∀ α ∈ S, ∀ β : Fin (N + 1) → ℕ, (∀ i, β i ≤ α i) → β ∈ S) (j : ℕ) :
    ∀ a ∈ slice S j, ∀ b : Fin N → ℕ, (∀ i, b i ≤ a i) → b ∈ slice S j := by sorry
