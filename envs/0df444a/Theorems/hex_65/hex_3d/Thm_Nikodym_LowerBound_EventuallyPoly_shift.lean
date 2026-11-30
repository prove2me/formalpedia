-- Prove2me | Theorems.hex_65.hex_3d.Thm_Nikodym_LowerBound_EventuallyPoly_shift
-- name    : Nikodym.LowerBound.EventuallyPoly.shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:49.983763+00:00
-- url     : https://prove2.me/theorems/653d7155-077b-5b96-a27a-5c6bfb2423df
-- title:
--   Eventually Poly: shift
-- statement:
--   Blueprint A03: eventually polynomial functions are closed under the shift `t ↦ h (t - e)`
--   (truncated subtraction is harmless since eventually `t ≥ e`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L82-L88
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L82-L88

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly

theorem Nikodym.LowerBound.EventuallyPoly.shift {h : ℕ → ℚ} (hh : EventuallyPoly h) (e : ℕ) :
    EventuallyPoly (fun t ↦ h (t - e)) := by sorry
