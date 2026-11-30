-- Prove2me | Theorems.hex_9d.hex_5e.Thm_ColomboGeneralK2_Odd_marsden_identity
-- name    : ColomboGeneralK2.Odd.marsden_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:40.71346+00:00
-- url     : https://prove2.me/theorems/9d5e7bba-565f-45d5-bb66-6ad9b52bacaa
-- title:
--   Odd: marsden identity
-- statement:
--   The full Marsden identity: for `y` in the interior region
--   `[K d, K (n-d-1))`, the monomial `(t - y)^d` expands in the degree-`d`
--   B-spline basis with the exact Marsden coefficients.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L460-L597
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L460-L597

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

theorem ColomboGeneralK2.Odd.marsden_identity {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (d : Nat) (hd : d + 1 ≤ n) (t y : ℝ)
    (hy : knotAt K d ≤ y ∧ y < knotAt K (n - d - 1)) :
    (t - y) ^ d = ∑ i : Fin (n - d - 1), marsdenPsi K d (i : Nat) t * splineOn K (i : Nat) d y := by sorry
