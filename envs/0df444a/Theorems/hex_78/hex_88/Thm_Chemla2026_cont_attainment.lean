-- Prove2me | Theorems.hex_78.hex_88.Thm_Chemla2026_cont_attainment
-- name    : Chemla2026.cont_attainment
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:56:49.708623+00:00
-- url     : https://prove2.me/theorems/7888ae66-ea76-5f94-bf80-d9cc76a2cdef
-- title:
--   Theorem 2.1(A): the continuous frontier equals h_M(2 eps)
-- statement:
--   For two bidders of value M > 0 with continuous bids in [0, M] and eps >= 0, the largest revenue shortfall of a joint distribution with both swap gaps at most eps equals h_M(2 eps); for eps <= M/2 it lies between sqrt(2 M eps) and 2 sqrt(2 M eps).
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Theorem 2.1(A)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem cont_attainment (M : ℝ) (hM0 : 0 < M) (ε : ℝ) (hε : 0 ≤ ε) :
    contFrontier M ε = hM M (2 * ε) ∧
    (ε ≤ M / 2 → Real.sqrt (M * (2 * ε)) ≤ contFrontier M ε ∧
      contFrontier M ε ≤ 2 * Real.sqrt (M * (2 * ε))) := by sorry

end Chemla2026
