-- Prove2me | Theorems.hex_87.hex_23.Thm_HuKim2026AlternatingSum_remark_4_2_two
-- name    : HuKim2026AlternatingSum.remark_4_2_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:54:23.912175+00:00
-- url     : https://prove2.me/theorems/8723234c-d7a8-5501-95d7-b8001fd5636f
-- title:
--   Remark 4.2: for p = 2 the only possible limit is 0
-- statement:
--   If m_j tends to 0 in Q_2 then m_j is eventually even and S_{m_j}(f) tends to 0.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 4, Remark 4.2

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem remark_4_2_two (f : ℚ[X]) (m : ℕ → ℕ)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[2])) atTop (𝓝 0)) :
    (∀ᶠ j in atTop, Even (m j)) ∧ Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[2])) atTop (𝓝 0) := by
  sorry

end HuKim2026AlternatingSum
