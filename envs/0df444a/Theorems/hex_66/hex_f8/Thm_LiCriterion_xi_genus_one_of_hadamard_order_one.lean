-- Prove2me | Theorems.hex_66.hex_f8.Thm_LiCriterion_xi_genus_one_of_hadamard_order_one
-- name    : LiCriterion.xi_genus_one_of_hadamard_order_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:23.144524+00:00
-- url     : https://prove2.me/theorems/66f806dc-8d78-5b3d-9e27-50ab3378ae16
-- title:
--   Li Criterion: xi genus one of hadamard order one
-- statement:
--   The Li Criterion construction uses the xi genus one of hadamard order one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardSummabilityBridge.lean#L60-L64
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardSummabilityBridge.lean#L60-L64

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion

theorem LiCriterion.xi_genus_one_of_hadamard_order_one
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    Summable (fun (ρ : NontrivialZero) => (1 : ℝ) / ‖ρ.val‖ ^ 2) := by sorry
