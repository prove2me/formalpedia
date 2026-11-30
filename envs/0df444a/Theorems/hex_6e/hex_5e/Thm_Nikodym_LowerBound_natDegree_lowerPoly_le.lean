-- Prove2me | Theorems.hex_6e.hex_5e.Thm_Nikodym_LowerBound_natDegree_lowerPoly_le
-- name    : Nikodym.LowerBound.natDegree_lowerPoly_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:49.077726+00:00
-- url     : https://prove2.me/theorems/6e5e4534-58ad-55c0-8951-9b1f0b9cb53c
-- title:
--   Lower Bound: nat Degree lower Poly le
-- statement:
--   Blueprint A04′: `lowerPoly k e` has degree at most `k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L60-L63
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L60-L63

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.natDegree_lowerPoly_le (k : ℕ) {Δ : ℕ} (e : Fin Δ → ℕ) :
    (lowerPoly k e).natDegree ≤ k := by sorry
