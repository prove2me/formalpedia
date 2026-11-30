-- Prove2me | Theorems.hex_8e.hex_ea.Thm_LiCriterion_paired_sum_formula_of_mtest_and_cauchy
-- name    : LiCriterion.paired_sum_formula_of_mtest_and_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:49:03.104055+00:00
-- url     : https://prove2.me/theorems/8eeab6ce-ef76-4d0a-a243-48bb5eefba81
-- title:
--   Li Criterion: paired sum formula of mtest and cauchy
-- statement:
--   Paired sum formula via the `ξ²` paired-factor route (M-test + Cauchy).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L36-L651
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L36-L651

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.paired_sum_formula_of_mtest_and_cauchy
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (hsep : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      (z ≠ 1) ∧ (∀ ρ : NontrivialZero, z ≠ 1 - 1 / ρ.val))
    (_hpair : ∀ ρ : NontrivialZero, ∃ ρ' : NontrivialZero, ρ'.val = 1 - ρ.val)
    (hhad : ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s) :
    ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero, liPairedSummand n ρ := by sorry
