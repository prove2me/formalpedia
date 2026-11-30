-- Prove2me | Theorems.hex_9c.hex_db.Thm_LiCriterion_biconditional_rh_li_of_weighted_standard_hypotheses
-- name    : LiCriterion.biconditional_rh_li_of_weighted_standard_hypotheses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:38.768798+00:00
-- url     : https://prove2.me/theorems/9cdb62f8-d122-5760-b19e-be0442b48281
-- title:
--   Li Criterion: biconditional rh li of weighted standard hypotheses
-- statement:
--   The Li Criterion construction uses the biconditional rh li of weighted standard hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L92-L99
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L92-L99

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion

theorem LiCriterion.biconditional_rh_li_of_weighted_standard_hypotheses
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : xi_factorization_prod_with_multiplicity) :
    (RiemannHypothesis ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by sorry
