-- Prove2me | Theorems.hex_cc.hex_f1.Thm_Chemla2026_grid_frontier_bounds
-- name    : Chemla2026.grid_frontier_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:56:26.13569+00:00
-- url     : https://prove2.me/theorems/ccf1b857-e671-5492-bc93-70e2f6d785d0
-- title:
--   Theorem 2.2(B): two-sided bounds on the grid frontier, attained
-- statement:
--   For two bidders of value M = J eta (J >= 2) and eps >= 0, the largest shortfall F_eta(eps) of a grid bid distribution with both swap gaps at most eps satisfies max{2 eta, h_M(2 eps) - 2 eta} <= F_eta(eps) <= min{M, h_M(2 eps) + 2 eta}, and the supremum is attained by some distribution.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Theorem 2.2(B)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem grid_frontier_bounds (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε) :
    max (2 * η) (hM (J * η) (2 * ε) - 2 * η) ≤ gridFrontier J η ε ∧
    gridFrontier J η ε ≤ min ((J : ℝ) * η) (hM (J * η) (2 * ε) + 2 * η) ∧
    ∃ μ : Profile (fun _ : Fin 2 => J) → ℝ, IsDist μ ∧ swapGap η μ 0 ≤ ε ∧
      swapGap η μ 1 ≤ ε ∧ shortfall η μ J = gridFrontier J η ε := by sorry

end Chemla2026
