-- Prove2me | Theorems.hex_d8.hex_8c.Thm_LiCriterion_taylorCoeff_eq_weighted_tsum
-- name    : LiCriterion.taylorCoeff_eq_weighted_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:37.333514+00:00
-- url     : https://prove2.me/theorems/d88cd83a-ba4a-5bdd-80cd-1f0b41df6f34
-- title:
--   Li Criterion: taylor Coeff eq weighted tsum
-- statement:
--   **The Li sum formula, with no hypotheses.**
--       `weighted_paired_sum_formula_of_standard_hypotheses`
--   with its two analytic inputs discharged from `order ξ ≤ 1`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L49-L56
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L49-L56

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.taylorCoeff_eq_weighted_tsum (n : ℕ) :
    taylorCoeff riemannXi n
      = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
          (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ := by sorry
