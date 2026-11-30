-- Prove2me | Theorems.hex_d7.hex_a7.Thm_FluidGreedyMatching_CliqueBomb_fl_matching_number
-- name    : FluidGreedyMatching.CliqueBomb.fl_matching_number
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:47.456035+00:00
-- url     : https://prove2.me/theorems/d7a7a1a2-cd30-41e3-9fb3-a65994a19076
-- title:
--   Matching number of the Double-Bomb graphs
-- statement:
--   For every $\sigma\in\mathbb R$, $\kappa\in\{0,1\}$ and $n\ge0$, the Double-Bomb graph $G_n^{\kappa}(\sigma)$ with $n$ hubs and antennas per side and $m=\lfloor\sigma n\rfloor$ satellites per side has
--   $$\nu\big(G_n^{\kappa}(\sigma)\big)=2n+m.$$
--
--   The paired edges $x_ix_i'$, $y_iy_i'$, $p_jq_j$ form a perfect matching of the $4n+2m$ vertices.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Section 4.2, p. 14 (ν = 2n+m)

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_matching_number (σ : ℝ) (κ : Bool) (n : ℕ) :
    matchingNumber (doubleBomb σ κ n) = 2 * n + satellites σ n := by sorry

end FluidGreedyMatching.CliqueBomb
