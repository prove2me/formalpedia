-- Prove2me | Theorems.hex_c5.hex_34.Thm_SumsDifferences_MultiScale_admissible_le_of_pairCeiling_multiscale_J
-- name    : SumsDifferences.MultiScale.admissible_le_of_pairCeiling_multiscale_J
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:54.36993+00:00
-- url     : https://prove2.me/theorems/c53497e6-79a9-53ca-aa37-d61b6b3d9a11
-- title:
--   Multi Scale: admissible le of pair Ceiling multiscale J
-- statement:
--   **Multi-scale transfer to admissible exponents.**  If every pair of finite sets of integers
--   satisfies `|X − Y| ≤ C |X + Y|^λ` (`C > 0`, `λ ≥ 1`), then every admissible exponent is at most
--   `2 − 1/λ + 1/J` for every `J ≥ 1`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L171-L215
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L171-L215

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale

theorem SumsDifferences.MultiScale.admissible_le_of_pairCeiling_multiscale_J {θ lam C : ℝ} (hlam : 1 ≤ lam) (hC : 0 < C)
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ C * (#(X + Y) : ℝ) ^ lam)
    (h : Admissible θ) {J : ℕ} (hJ : 1 ≤ J) : θ ≤ 2 - 1 / lam + 1 / J := by sorry
