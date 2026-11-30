-- Prove2me | Theorems.hex_77.hex_f1.Thm_LiCriterion_xi_weighted_genus_one_of_hadamard_order_one
-- name    : LiCriterion.xi_weighted_genus_one_of_hadamard_order_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:31:52.34334+00:00
-- url     : https://prove2.me/theorems/77f10678-0224-5bcd-826b-2ba7cda55eec
-- title:
--   Li Criterion: xi weighted genus one of hadamard order one
-- statement:
--   Genus-1 summability from the order-`≤ 1` Hadamard hypotheses for `riemannXi`.
--
--   This is the clean replacement path for the old zero-counting bridge: use the multiplicity-aware
--   Hadamard summability theorem and then compare termwise with the unweighted series, noting that every
--   zero has multiplicity at least `1`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardSummabilityBridge.lean#L34-L58
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardSummabilityBridge.lean#L34-L58

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion

theorem LiCriterion.xi_weighted_genus_one_of_hadamard_order_one
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    Summable (fun ρ : NontrivialZero =>
      (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by sorry
