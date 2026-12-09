-- Prove2me | Theorems.hex_83.hex_c9.Thm_PPSLattice_dmax_le_one_add_four_clog
-- name    : PPSLattice.dmax_le_one_add_four_clog
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:21:19.10721+00:00
-- url     : https://prove2.me/theorems/83c94cff-f561-51f2-b5ef-2c10880b3b0b
-- title:
--   Logarithmic depth of the exact NAND membership circuits
-- statement:
--   The maximum depth over the mission's actual set-membership circuits is at most one plus four times the ceiling of the binary logarithm of the population.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, proof of Claim 4.10.

import Definitions.hex_30.hex_4e.Def_PPSLattice_dmax
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice
theorem dmax_le_one_add_four_clog (N : ℕ) : dmax N ≤ 1+4*Nat.clog 2 N := by sorry
end PPSLattice
