-- Prove2me | Theorems.hex_5e.hex_de.Thm_LiCriterion_li_criterion_rh_iff
-- name    : LiCriterion.li_criterion_rh_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:19.798525+00:00
-- url     : https://prove2.me/theorems/5ede0432-46d6-4594-8cce-e73d9bd5f2cd
-- title:
--   Li Criterion: li criterion rh iff
-- statement:
--   **Li's criterion for the Riemann zeta function (unconditional).**
--
--   The Riemann Hypothesis (Mathlib's `RiemannHypothesis`) holds if and only if every Li–Keiper
--   coefficient of `riemannXi` — the `n`-th Taylor coefficient at `0` of the logarithmic derivative
--   of `s ↦ riemannXi (1/(1-s))` — has nonnegative real part.
--
--   This is `biconditional_rh_li_of_hadamard_order_one` with its two order inputs discharged.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiOrderBridge.lean#L68-L70
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiOrderBridge.lean#L68-L70

import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.li_criterion_rh_iff :
    RiemannHypothesis ↔ (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re) := by sorry
