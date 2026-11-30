-- Prove2me | Theorems.hex_7b.hex_03.Thm_MetricCodes_Spherical_neg_mul_logb_le_sphericalEntropy
-- name    : MetricCodes.Spherical.neg_mul_logb_le_sphericalEntropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:29.434958+00:00
-- url     : https://prove2.me/theorems/7b038ed1-20e5-42a8-8415-e0ea1d887c1d
-- title:
--   MetricCodes.Spherical.neg_mul_logb_le_sphericalEntropy
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
open Filter Topology
open scoped Topology

theorem MetricCodes.Spherical.neg_mul_logb_le_sphericalEntropy {b : ℝ} (hb : 0 ≤ b) :
    b * (-Real.logb 2 b) ≤ MetricCodes.sphericalEntropy b := by sorry
