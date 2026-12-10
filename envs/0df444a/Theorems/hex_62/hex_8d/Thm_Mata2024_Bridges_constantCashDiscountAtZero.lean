-- Prove2me | Theorems.hex_62.hex_8d.Thm_Mata2024_Bridges_constantCashDiscountAtZero
-- name    : Mata2024.Bridges.constantCashDiscountAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:56:21.167413+00:00
-- url     : https://prove2.me/theorems/628d4021-e597-5b46-9c2e-c22a97594629
-- title:
--   ConstantCashDiscountAtZero
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.constantCashDiscountAtZero (q c : ℝ) (hc : 0≤c) :
    discountedIntegral q (fun _ : ℝ≥0 => c)=ENNReal.ofReal c := by sorry
