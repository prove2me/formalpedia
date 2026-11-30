-- Prove2me | Theorems.hex_67.hex_48.Thm_MetricCodes_johnsonAmbientDimension_eq_of_fibre
-- name    : MetricCodes.johnsonAmbientDimension_eq_of_fibre
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:20.207146+00:00
-- url     : https://prove2.me/theorems/67485309-638e-42a3-b1c1-98ada5b62988
-- title:
--   MetricCodes.johnsonAmbientDimension_eq_of_fibre
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open scoped BigOperators
open Finset

theorem MetricCodes.johnsonAmbientDimension_eq_of_fibre (n p q L : ℕ)
    (hpq : p + q ≤ L) (hL : L ≤ n / 2) :
    johnsonAmbientDimension n (p + q) L =
      n.choose L - precedingBinomial n (p + q) := by sorry
