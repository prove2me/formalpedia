-- Prove2me | Theorems.hex_89.hex_e0.Thm_SumsDifferences_lamSup_le_of_pair_ceiling
-- name    : SumsDifferences.lamSup_le_of_pair_ceiling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:21.611605+00:00
-- url     : https://prove2.me/theorems/89e008af-c46a-44d1-9f00-a9feb8ea1296
-- title:
--   Sums Differences: lam Sup le of pair ceiling
-- statement:
--   Every constant-free pair ceiling exponent is at least `λ_*`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L294-L296
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L294-L296

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences

theorem SumsDifferences.lamSup_le_of_pair_ceiling {lam : ℝ}
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lam) : lamSup ≤ lam := by sorry
