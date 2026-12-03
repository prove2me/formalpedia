-- Prove2me | Theorems.hex_c2.hex_1a.Thm_HKOT23_BHH_doubled_window_mixing_margin
-- name    : HKOT23.BHH.doubled_window_mixing_margin
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:14.317803+00:00
-- url     : https://prove2.me/theorems/c21aea8e-ec42-54f7-8e7b-353e2e5759a6
-- title:
--   The repaired mixing parameter has a margin for the doubled window
-- statement:
--   For every positive integer $\ell$, define $\varepsilon=1/(2\sqrt\ell)$. Then
--   $$\varepsilon\sqrt{2\ell}\le\frac34.$$
--
--   This scalar estimate verifies a uniform margin in the martingale smallness condition after doubling the window to handle the boundary.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientGapCoefficient.lean, theorem at line 9](/home/krivi/internship/lean/Solutions/HKOT23AmbientGapCoefficient.lean:9) (source module Solutions.HKOT23AmbientGapCoefficient). Local scalar coefficient estimates for the doubled boundary window and repaired epsilon=1/(2 sqrt ell); these inequalities do not assert an unconditional Hamiltonian gap. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.doubled_window_mixing_margin (ell : ℕ) (hell : 0 < ell) :
    (1/(2*Real.sqrt (ell:ℝ)))*Real.sqrt (2*ell:ℕ) ≤ 3/4 := by sorry
