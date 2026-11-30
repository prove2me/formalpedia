-- Prove2me | Theorems.hex_5e.hex_99.Thm_FluidGreedyMatching_CliqueBomb_fl_limDrift_lipschitz
-- name    : FluidGreedyMatching.CliqueBomb.fl_limDrift_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:40.935054+00:00
-- url     : https://prove2.me/theorems/5e994911-0a1a-4fbd-8ce6-6b140f7bd543
-- title:
--   The limiting Double-Bomb drift is Lipschitz on the working box
-- statement:
--   Fix $\kappa\in\{0,1\}$ and $e>0$, and let $F(z)=g(z)/u(z)$ be the limiting step-time drift of the eight Double-Bomb counters (Eq. (5.2) divided by the active mass $u$). There is $L\ge0$ such that for all $z,z'$ in the box $\{0\le z_i\le 3,\ z_1,z_2\ge e\}$ and every coordinate $i$,
--   $$|F_i(z)-F_i(z')|\le L\,\|z-z'\|_\infty.$$
--
--   On the box all denominators ($u$, $\eta_X$, $\eta_Y$) are bounded below by multiples of $e$, so $F$ is a rational map with bounded denominators; this is the regularity part of (C2).
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Lemma 5.1 (C2), p. 24

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_limDrift_lipschitz (κ : Bool) (e : ℝ) (he : 0 < e) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z z' : Vec 8, inBox e z → inBox e z' →
      ∀ i, |limDrift κ z i - limDrift κ z' i| ≤ L * ‖z - z'‖ := by sorry

end FluidGreedyMatching.CliqueBomb
