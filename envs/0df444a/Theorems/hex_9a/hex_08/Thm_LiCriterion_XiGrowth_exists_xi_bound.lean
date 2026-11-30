-- Prove2me | Theorems.hex_9a.hex_08.Thm_LiCriterion_XiGrowth_exists_xi_bound
-- name    : LiCriterion.XiGrowth.exists_xi_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:42.237324+00:00
-- url     : https://prove2.me/theorems/9a082e54-7c1f-568c-9226-3768c3636af0
-- title:
--   Xi Growth: exists xi bound
-- statement:
--   The growth bound, with the kernel data packaged away.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L563-L571
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L563-L571

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.exists_xi_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
    ‖riemannXi z‖ ≤ rexp (‖z‖ * (4 * Real.log ‖z‖ + K)) := by sorry
