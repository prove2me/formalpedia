-- Prove2me | Theorems.hex_75.hex_26.Thm_ElliottHalberstam_norm_logPowCpow_sub_le
-- name    : ElliottHalberstam.norm_logPowCpow_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:53:59.695241+00:00
-- url     : https://prove2.me/theorems/752676e6-a247-5217-8438-b4c449514020
-- title:
--   The weight (log u)^j u^{−s} is Lipschitz on [n, n + 1]
-- statement:
--   Let $j \in \mathbb{N}$, $\mathrm{Re}\,s \ge 1$, $n \ge 1$ and $x, y \in [n, n+1]$. With $w(u) = (\log u)^j u^{-s}$ (`logPowCpow`),
--   $$|w(y) - w(x)| \le \frac{(j + |s|)(2 + \log n)^j}{n^2}\,|y - x| .$$
--
--   _Role:_ controls the error in partial summation for Dirichlet series near $\mathrm{Re}\,s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L122-L183

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.norm_logPowCpow_sub_le (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) (hy : y ∈ Set.Icc (n : ℝ) (n + 1)) :
    ‖logPowCpow j s y - logPowCpow j s x‖
      ≤ (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 * ‖y - x‖ := by sorry
