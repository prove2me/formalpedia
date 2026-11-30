-- Prove2me | Theorems.hex_49.hex_f0.Thm_ColomboGeneralK2_Odd_marsden_interior_coeff
-- name    : ColomboGeneralK2.Odd.marsden_interior_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:51.371702+00:00
-- url     : https://prove2.me/theorems/49f0de1e-863e-46bd-bac6-c46a875ebff3
-- title:
--   Odd: marsden interior coeff
-- statement:
--   Interior coefficient matching: one degree step of the Marsden induction
--   for a window with a genuinely non-flat top gap.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L418-L455
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L418-L455

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.marsden_interior_coeff {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (d j : Nat) (t y : ℝ) (hj0 : 0 < j) (hne : knotAt K (j + d + 1) ≠ knotAt K j) :
    ((t - knotAt K (j + d + 1)) * marsdenPsi K d j t * wLK K j d y +
        (t - knotAt K (j + d)) * marsdenPsi K d (j - 1) t * wRK K (j - 1) d y) *
          splineOn K j d y =
      (t - y) * marsdenPsi K d j t * splineOn K j d y := by sorry
