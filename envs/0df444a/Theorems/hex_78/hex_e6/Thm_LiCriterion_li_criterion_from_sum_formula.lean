-- Prove2me | Theorems.hex_78.hex_e6.Thm_LiCriterion_li_criterion_from_sum_formula
-- name    : LiCriterion.li_criterion_from_sum_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:19.563124+00:00
-- url     : https://prove2.me/theorems/78e699d6-998f-4390-b7d1-56a5092ee07e
-- title:
--   Li Criterion: li criterion from sum formula
-- statement:
--   The Li Criterion construction uses the li criterion from sum formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L2187-L2194
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L2187-L2194

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.li_criterion_from_sum_formula
    (hgenus : Summable (fun (ρ : NontrivialZero) => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (Hsum : ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero, liPairedSummand n ρ) :
    (∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1/2) ↔
    (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re) := by sorry
