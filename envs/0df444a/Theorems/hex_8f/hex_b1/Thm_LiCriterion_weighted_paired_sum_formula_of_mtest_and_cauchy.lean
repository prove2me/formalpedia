-- Prove2me | Theorems.hex_8f.hex_b1.Thm_LiCriterion_weighted_paired_sum_formula_of_mtest_and_cauchy
-- name    : LiCriterion.weighted_paired_sum_formula_of_mtest_and_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:08:24.692586+00:00
-- url     : https://prove2.me/theorems/8fb15ecb-34c3-4565-a75f-8dfb3477f909
-- title:
--   Li Criterion: weighted paired sum formula of mtest and cauchy
-- statement:
--   Weighted paired sum formula via the multiplicity-aware paired-linear-factor route.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L654-L1232
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L654-L1232

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.weighted_paired_sum_formula_of_mtest_and_cauchy
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hsep : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      (z ≠ 1) ∧ (∀ ρ : NontrivialZero, z ≠ 1 - 1 / ρ.val))
    (hhad : xi_factorization_prod_with_multiplicity) :
    ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
            (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ := by sorry
