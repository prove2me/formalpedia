-- Prove2me | Theorems.hex_56.hex_fc.Thm_HuKim2026AlternatingSum_remark_4_2_zero
-- name    : HuKim2026AlternatingSum.remark_4_2_zero
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:53:57.165074+00:00
-- url     : https://prove2.me/theorems/56fc9405-5188-57dd-9df8-3ca1c9f914ca
-- title:
--   Remark 4.2: if Lambda(f) = 0 the limit is 0 for every parity pattern
-- statement:
--   If Lambda(f) = 0 and m_j tends to 0 in Q_p, then S_{m_j}(f) tends to 0.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 4, Remark 4.2

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem remark_4_2_zero (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (hf : Lam f = 0) (m : ℕ → ℕ)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[p])) atTop (𝓝 0)) :
    Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[p])) atTop (𝓝 0) := by
  sorry

end HuKim2026AlternatingSum
