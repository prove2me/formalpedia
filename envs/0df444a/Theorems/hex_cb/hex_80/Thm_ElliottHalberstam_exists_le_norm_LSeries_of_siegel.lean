-- Prove2me | Theorems.hex_cb.hex_80.Thm_ElliottHalberstam_exists_le_norm_LSeries_of_siegel
-- name    : ElliottHalberstam.exists_le_norm_LSeries_of_siegel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:57:08.164916+00:00
-- url     : https://prove2.me/theorems/cb80b525-c0eb-5e32-beb6-36883bbef24a
-- title:
--   Lower bound for L(s, χ) for all non-principal χ, assuming Siegel's theorem
-- statement:
--   Assume Siegel's theorem ($|L(1,\chi)| \gg_\varepsilon q^{-\varepsilon}$ for real non-principal $\chi$). Then for every $\varepsilon > 0$ there is $c > 0$ such that for every $q \ge 1$, every non-principal $\chi$ modulo $q$ and every $s$ with $1 < \mathrm{Re}\,s \le 2$ and $\mathrm{Re}\,s - 1 \le c\,q^{-\varepsilon}$,
--   $$|L(s,\chi)| \ge \frac{c\,(\mathrm{Re}\,s - 1)^{3/4}\,q^{-\varepsilon}}{1 + \log(q|s|)} .$$
--
--   _Role:_ the lower bound that feeds the Perron-formula estimate for $\psi(x,\chi)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L346-L462

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_le_norm_LSeries_of_siegel (hS : SiegelStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      c * (s.re - 1) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (-ε) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by sorry
