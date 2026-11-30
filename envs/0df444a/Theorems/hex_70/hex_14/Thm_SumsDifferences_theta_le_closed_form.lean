-- Prove2me | Theorems.hex_70.hex_14.Thm_SumsDifferences_theta_le_closed_form
-- name    : SumsDifferences.theta_le_closed_form
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:33.440816+00:00
-- url     : https://prove2.me/theorems/70142cc0-00ef-54e5-be4c-43cd2b168281
-- title:
--   Sums Differences: theta le closed form
-- statement:
--   **Corollary 1.3: `θ ≤ (13524 e − 7359)/(9451 e − 3286) ≈ 1.3123733021151`**, from
--   `θ ≤ 2 − 1/λ_*` (Theorem 1.2, `theta_le_two_sub_inv_lamSup`) and `λ_* ≤ λ∞`
--   (`lamSup_le_closed_form`); standard axioms only.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L209-L222
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L209-L222

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences

theorem SumsDifferences.theta_le_closed_form : theta ≤ (13524 * exp 1 - 7359) / (9451 * exp 1 - 3286) := by sorry
