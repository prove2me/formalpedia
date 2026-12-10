-- Prove2me | Theorems.hex_6f.hex_6a.Thm_Chemla2026_cont_upper_bound
-- name    : Chemla2026.cont_upper_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:57:19.807966+00:00
-- url     : https://prove2.me/theorems/6f6a0435-fdb9-5f5d-b037-a684795b5ac6
-- title:
--   Theorem 2.1(C): the square-root shortfall bound for continuous bids
-- statement:
--   With continuous bids in [0, v_i], values non-increasing and second-highest value M > 0, any joint bid distribution has revenue shortfall at most h_M(e_1 + e_2) <= 2 sqrt(M (e_1 + e_2)), where e_1, e_2 are the floor-deviation gains of the two highest-value bidders.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Theorem 2.1(C)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem cont_upper_bound {n : ℕ} (v : Fin (n + 2) → ℝ) (hv : Antitone v) (hv1 : 0 < v 1)
    (μ : MeasureTheory.Measure (Fin (n + 2) → ℝ)) (hμ : IsContDist v μ) :
    contShortfall μ (v 1) ≤
        hM (v 1) (contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1)) ∧
      hM (v 1) (contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1)) ≤
        2 * Real.sqrt (v 1 * (contFloorGap v μ 0 (v 1) + contFloorGap v μ 1 (v 1))) := by sorry

end Chemla2026
