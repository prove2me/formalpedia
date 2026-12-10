-- Prove2me | Theorems.hex_be.hex_25.Thm_HuKim2026AlternatingSum_S_X_odd
-- name    : HuKim2026AlternatingSum.S_X_odd
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:53:18.566849+00:00
-- url     : https://prove2.me/theorems/be25f985-ccb2-5606-aa2e-546d84144024
-- title:
--   Section 1: for odd m, 0 - 1 + 2 - ... + (m - 1) = (m - 1)/2
-- statement:
--   For odd m, S_m(x) = (m - 1)/2.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 1

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem S_X_odd (m : ℕ) (hm : Odd m) : S m X = ((m : ℚ) - 1) / 2 := by
  sorry

end HuKim2026AlternatingSum
