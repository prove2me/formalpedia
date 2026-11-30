-- Prove2me | Theorems.hex_97.hex_ee.Thm_Nikodym_LowerBound_EventuallyPoly_add
-- name    : Nikodym.LowerBound.EventuallyPoly.add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:36:30.421054+00:00
-- url     : https://prove2.me/theorems/97ee5f34-d3d6-5ac0-aedb-f8248cf555df
-- title:
--   Eventually Poly: add
-- statement:
--   Blueprint A03: eventually polynomial functions are closed under addition.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L62-L68
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L62-L68

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly

theorem Nikodym.LowerBound.EventuallyPoly.add {f g : ℕ → ℚ} (hf : EventuallyPoly f) (hg : EventuallyPoly g) :
    EventuallyPoly (fun t ↦ f t + g t) := by sorry
