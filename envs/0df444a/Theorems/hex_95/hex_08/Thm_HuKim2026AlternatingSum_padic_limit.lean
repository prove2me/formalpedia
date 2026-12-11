-- Prove2me | Theorems.hex_95.hex_08.Thm_HuKim2026AlternatingSum_padic_limit
-- name    : HuKim2026AlternatingSum.padic_limit
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:48:57.021093+00:00
-- url     : https://prove2.me/theorems/95080dcd-46c2-566e-b31b-997e4a262b32
-- title:
--   Theorem 4.1: the p-adic limits of S_m(f)
-- statement:
--   Let p be prime, f a polynomial and m_j positive integers tending to 0 in Q_p. If every m_j is odd then S_{m_j}(f) tends to Lambda(f) in Q_p; if every m_j is even then S_{m_j}(f) tends to 0.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 4, Theorem 4.1

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem padic_limit (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (m : ℕ → ℕ) (_hpos : ∀ j, 0 < m j)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[p])) atTop (𝓝 0)) :
    ((∀ j, Odd (m j)) →
        Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[p])) atTop (𝓝 ((Lam f : ℚ) : ℚ_[p]))) ∧
      ((∀ j, Even (m j)) → Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[p])) atTop (𝓝 0)) := by
  sorry

end HuKim2026AlternatingSum
