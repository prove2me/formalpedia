-- Prove2me | Theorems.hex_c8.hex_8d.Thm_ElliottHalberstam_exists_le_norm_LSeries_of_sq_ne_one
-- name    : ElliottHalberstam.exists_le_norm_LSeries_of_sq_ne_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:56:33.434321+00:00
-- url     : https://prove2.me/theorems/c88dd611-20e5-5de8-8e19-0bc81012c332
-- title:
--   Lower bound for L(s, χ) when χ² is non-principal
-- statement:
--   There is $c > 0$ such that for every $q \ge 1$, every Dirichlet character $\chi$ modulo $q$ with $\chi^2 \ne \chi_0$, and every $s$ with $1 < \mathrm{Re}\,s \le 2$,
--   $$|L(s,\chi)| \ge \frac{c\,(\mathrm{Re}\,s - 1)^{3/4}}{1 + \log(q|s|)} .$$
--
--   _Role:_ the zero-free-region type lower bound for complex characters, from the 3-4-1 inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L169-L207

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_le_norm_LSeries_of_sq_ne_one :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      c * (s.re - 1) ^ (3 / 4 : ℝ) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by sorry
