-- Prove2me | Theorems.hex_d5.hex_d7.Thm_Abuhlail2026_ex_2_12
-- name    : Abuhlail2026.ex_2_12
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:00:39.259029+00:00
-- url     : https://prove2.me/theorems/d5d71021-a094-51a6-9a95-f8805ce43e10
-- title:
--   Example 2.12: local units cannot be dropped
-- statement:
--   In $\mathbb Z/p$ with zero multiplication, $\{0\}$ is the unique maximal ideal and is k-maximal, but it is neither prime nor semiprime, and there are no local units.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Example 2.12

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem ex_2_12 (p : ℕ) [Fact p.Prime] :
    (zeroMulZMod p).IsCommutative ∧
      (∀ m, (zeroMulZMod p).IsMaximal m ↔ m = {0}) ∧ (zeroMulZMod p).IsKMaximal {0} ∧
      ¬ (zeroMulZMod p).IsPrime {0} ∧ ¬ (zeroMulZMod p).IsSemiprime {0} ∧
      ¬ (zeroMulZMod p).HasLocalUnits := by sorry

end Abuhlail2026
