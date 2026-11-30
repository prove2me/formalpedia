-- Prove2me | Theorems.hex_86.hex_d5.Thm_LiCriterion_li_criterion_equiv_of_weighted_standard_hypotheses
-- name    : LiCriterion.li_criterion_equiv_of_weighted_standard_hypotheses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:06:02.382015+00:00
-- url     : https://prove2.me/theorems/86d5af6f-d5e6-4851-90f1-f621c2ca559a
-- title:
--   Li Criterion: li criterion equiv of weighted standard hypotheses
-- statement:
--   The Li Criterion construction uses the li criterion equiv of weighted standard hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L2213-L2224
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L2213-L2224

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.li_criterion_equiv_of_weighted_standard_hypotheses
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : xi_factorization_prod_with_multiplicity) :
    ((∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1 / 2) ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by sorry
