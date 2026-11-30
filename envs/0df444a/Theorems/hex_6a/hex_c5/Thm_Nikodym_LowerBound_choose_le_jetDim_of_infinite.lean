-- Prove2me | Theorems.hex_6a.hex_c5.Thm_Nikodym_LowerBound_choose_le_jetDim_of_infinite
-- name    : Nikodym.LowerBound.choose_le_jetDim_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:27.126403+00:00
-- url     : https://prove2.me/theorems/6ac5429f-6cdf-5868-9213-e8b298b42a6d
-- title:
--   Lower Bound: choose le jet Dim of infinite
-- statement:
--   Blueprint J02: **the local jet minimum.** For `K` infinite, `I` a prime ideal of
--   `P = MvPolynomial (Fin d) K`, `x` a rational point on `I` (i.e. `I ≤ 𝔪ₓ`) and `r ≥ 1`,
--   `(r + k - 1).choose k ≤ jetDim I x r` where `k = quotDim I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L232-L238
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L232-L238

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K)

theorem Nikodym.LowerBound.choose_le_jetDim_of_infinite [Infinite K] (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (x : Fin d → K) (hx : I ≤ pointIdeal x) {r : ℕ} (hr : 1 ≤ r) :
    (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I x r := by sorry
