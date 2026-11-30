-- Prove2me | Theorems.hex_64.hex_c1.Thm_Gleason_one_sub_le_cos_arg_div_pow
-- name    : Gleason.one_sub_le_cos_arg_div_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:28:44.131593+00:00
-- url     : https://prove2.me/theorems/64c1444b-b386-4621-ad4c-208997e6b4d7
-- title:
--   Gleason: one sub le cos arg div pow
-- statement:
--   **The growth factor tends to one:** `(cos (arg u / n))ⁿ ≥ 1 − π²/(2n)` for `n ≥ 3`, by
--   `cos x ≥ 1 − x²/2` and Bernoulli's inequality.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L401-L427
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L401-L427

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason

theorem Gleason.one_sub_le_cos_arg_div_pow (u : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    1 - Real.pi ^ 2 / (2 * n) ≤ Real.cos (Complex.arg u / n) ^ n := by sorry
