-- Prove2me | Theorems.hex_53.hex_2d.Thm_HuKim2026AlternatingSum_three_adic_quarter
-- name    : HuKim2026AlternatingSum.three_adic_quarter
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:55:02.344314+00:00
-- url     : https://prove2.me/theorems/532dd801-f531-553d-a154-dca769377957
-- title:
--   Section 4: the 3-adic expansion 1/4 = 1 + 2*3 + 0*3^2 + 2*3^3 + ...
-- statement:
--   The partial sums of 1 + 2*3 + 0*3^2 + 2*3^3 + 0*3^4 + 2*3^5 + ... (digit 1 at position 0, then 2 at odd and 0 at even positions) tend to 1/4 in Q_3.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 4

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem three_adic_quarter :
    Tendsto (fun n : ℕ => ∑ k ∈ range n,
      (((if k = 0 then 1 else if Odd k then 2 else 0 : ℕ) : ℚ_[3]) * 3 ^ k)) atTop (𝓝 (1 / 4)) := by
  sorry

end HuKim2026AlternatingSum
