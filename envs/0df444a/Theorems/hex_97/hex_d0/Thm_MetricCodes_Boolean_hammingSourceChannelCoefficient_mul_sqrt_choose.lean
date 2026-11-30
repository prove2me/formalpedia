-- Prove2me | Theorems.hex_97.hex_d0.Thm_MetricCodes_Boolean_hammingSourceChannelCoefficient_mul_sqrt_choose
-- name    : MetricCodes.Boolean.hammingSourceChannelCoefficient_mul_sqrt_choose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:18.697767+00:00
-- url     : https://prove2.me/theorems/97d03bb1-b951-46ce-8289-fadd42b1378a
-- title:
--   MetricCodes.Boolean.hammingSourceChannelCoefficient_mul_sqrt_choose
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
noncomputable section
open scoped BigOperators Matrix
open MetricCodes.Boolean
variable {n : ℕ}

theorem MetricCodes.Boolean.hammingSourceChannelCoefficient_mul_sqrt_choose
    {n k L : ℕ} (hkL : k ≤ L) (hLn : L + k ≤ n)
    (m i : Fin (L - k + 1)) :
    hammingSourceChannelCoefficient n k L m i *
        Real.sqrt (n.choose (k + i.val) : ℝ) =
      MetricCodes.hammingJacobiMatrix n k L m i *
        Real.sqrt (n.choose (k + m.val) : ℝ) := by sorry
