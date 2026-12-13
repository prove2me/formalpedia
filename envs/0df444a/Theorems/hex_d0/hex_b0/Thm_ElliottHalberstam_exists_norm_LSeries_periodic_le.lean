-- Prove2me | Theorems.hex_d0.hex_b0.Thm_ElliottHalberstam_exists_norm_LSeries_periodic_le
-- name    : ElliottHalberstam.exists_norm_LSeries_periodic_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:54:32.372665+00:00
-- url     : https://prove2.me/theorems/d0b048d6-03f7-588f-97f1-13e86ef5ac2e
-- title:
--   Dirichlet series of a periodic mean-zero sequence near Re s = 1
-- statement:
--   For every $j \in \mathbb{N}$ there is $C > 0$ such that for every $q \ge 1$, every $f : \mathbb{Z}/q \to \mathbb{C}$ with $\sum f = 0$ and $|f| \le 1$, and every $s$ with $\mathrm{Re}\,s \ge 1$,
--   $$\Big|\sum_{n\ge1}f(n)(\log n)^j n^{-s}\Big| \le C\big(1 + \log(q(j + |s|))\big)^{j+1}.$$
--
--   _Role:_ gives the upper bounds for $L(s,\chi)$ and its derivatives near the line $\mathrm{Re}\,s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L314-L420

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_periodic_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℂ), ∑ i, f i = 0 → (∀ i, ‖f i‖ ≤ 1) →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by sorry
