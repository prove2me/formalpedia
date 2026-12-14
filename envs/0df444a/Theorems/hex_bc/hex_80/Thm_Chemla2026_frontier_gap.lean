-- Prove2me | Theorems.hex_bc.hex_80.Thm_Chemla2026_frontier_gap
-- name    : Chemla2026.frontier_gap
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:57:10.176266+00:00
-- url     : https://prove2.me/theorems/bc80d4fc-99fb-5b6b-882a-e1b0b327e006
-- title:
--   Theorem 2.2(G): the grid and continuous frontiers differ by exactly 2 eta at worst
-- statement:
--   For two bidders of value M = J eta (J >= 2), the grid frontier and the continuous frontier differ by exactly 2 eta at eps = 0, and the supremum over eps >= 0 of |F_eta(eps) - F_0(eps)| equals 2 eta.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Theorem 2.2(G)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem frontier_gap (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) :
    |gridFrontier J η 0 - contFrontier (J * η) 0| = 2 * η ∧
    sSup ((fun ε => |gridFrontier J η ε - contFrontier (J * η) ε|) '' Set.Ici 0) = 2 * η := by sorry

end Chemla2026
