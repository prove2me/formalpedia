-- Prove2me | Theorems.hex_c2.hex_d1.Thm_LiCriterion_weighted_paired_sum_formula_of_standard_hypotheses
-- name    : LiCriterion.weighted_paired_sum_formula_of_standard_hypotheses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:52:55.166656+00:00
-- url     : https://prove2.me/theorems/c2d1798b-048a-40a6-ba31-ad0ef2145355
-- title:
--   Li Criterion: weighted paired sum formula of standard hypotheses
-- statement:
--   Weighted paired sum formula under the standard multiplicity-aware hypotheses.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1719-L1729
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1719-L1729

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.weighted_paired_sum_formula_of_standard_hypotheses
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : xi_factorization_prod_with_multiplicity) :
    ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
            (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ := by sorry
