-- Prove2me | Theorems.hex_6f.hex_d6.Thm_Nikodym_LowerBound_EventuallyPoly_partialSum
-- name    : Nikodym.LowerBound.EventuallyPoly.partialSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:19.57106+00:00
-- url     : https://prove2.me/theorems/6fd639d1-9b66-4a28-b9e7-7b8d93958890
-- title:
--   Eventually Poly: partial Sum
-- statement:
--   Blueprint A03: eventually polynomial functions are closed under partial sums
--   `t ↦ ∑_{u ≤ t} h u`: the initial non-polynomial segment contributes a constant.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L113-L132
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L113-L132

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly

theorem Nikodym.LowerBound.EventuallyPoly.partialSum {h : ℕ → ℚ} (hh : EventuallyPoly h) :
    EventuallyPoly (fun t ↦ ∑ u ∈ range (t + 1), h u) := by sorry
