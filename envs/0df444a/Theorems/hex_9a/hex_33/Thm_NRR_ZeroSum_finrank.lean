-- Prove2me | Theorems.hex_9a.hex_33.Thm_NRR_ZeroSum_finrank
-- name    : NRR.ZeroSum.finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:16.258776+00:00
-- url     : https://prove2.me/theorems/9a33a0ac-f417-5ec0-90c9-ab175fa249e1
-- title:
--   Zero Sum: finrank
-- statement:
--   Dimension of the standard zero-sum representation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ZeroSumAlgebra.lean#L115-L126
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ZeroSumAlgebra.lean#L115-L126

import Definitions.hex_1e.hex_ed.Def_NRR_PrimeModel_PhaseInterfaces
import Definitions.hex_34.hex_d1.Def_NRR_PrimeModel_ZeroSumAlgebra
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {n : ℕ}

theorem NRR.ZeroSum.finrank (hn : 0 < n) :
    Module.finrank ℝ (ZeroSum n) = n - 1 := by sorry
