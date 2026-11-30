-- Prove2me | Theorems.hex_b7.hex_14.Thm_LatinQuarter_defining_set_lower_bound
-- name    : LatinQuarter.defining_set_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:21:45.995664+00:00
-- url     : https://prove2.me/theorems/b714ee24-8170-4bb2-bd20-4d1499905eba
-- title:
--   Latin Quarter: defining set lower bound
-- statement:
--   Every defining set in every labelled Latin square has at least the
--   quarter-square number of clues. No restriction on the completed square
--   or on the distribution of its clues is assumed.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LatinQuarter/LowerBound.lean#L51-L59
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LatinQuarter/LowerBound.lean#L51-L59

module
public import Definitions.hex_15.hex_e7.Def_LeanPool_LatinQuarter_Counting
public import Definitions.hex_ba.hex_f5.Def_LeanPool_LatinQuarter_Shifted
public import Definitions.hex_2f.hex_e7.Def_LeanPool_LatinQuarter_Budget
public import Definitions.hex_d4.hex_f5.Def_LeanPool_LatinQuarter_LowerBound
set_option autoImplicit true
@[expose] public section
public section
open LatinQuarter
open scoped BigOperators Matrix
open MvPolynomial

theorem LatinQuarter.defining_set_lower_bound {n : ℕ} (P : Finset (Cell n))
    (L : Square n) (h : IsDefining P L) : n * n / 4 ≤ P.card := by sorry
