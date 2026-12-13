-- Prove2me | Theorems.hex_8f.hex_7a.Thm_ElliottHalberstam_exists_le_norm_LSeries_of_sq_eq_one
-- name    : ElliottHalberstam.exists_le_norm_LSeries_of_sq_eq_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:56:45.351565+00:00
-- url     : https://prove2.me/theorems/8f7a354b-9928-5b1a-9048-2f16c789244c
-- title:
--   Lower bound for L(s, χ) for real χ away from the real axis
-- statement:
--   There is $c > 0$ such that for every $q \ge 1$, every Dirichlet character $\chi$ modulo $q$ with $\chi^2 = \chi_0$, every $s$ with $1 < \mathrm{Re}\,s \le 2$, and every $0 < \tau \le 1$ with $\tau \le |\mathrm{Im}\,s|$,
--   $$|L(s,\chi)| \ge \frac{c\,(\mathrm{Re}\,s - 1)^{3/4}\,\tau}{1 + \log(q|s|)} .$$
--
--   _Role:_ the lower bound for real characters away from $s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L209-L257

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_le_norm_LSeries_of_sq_eq_one :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → τ ≤ |s.im| →
      c * (s.re - 1) ^ (3 / 4 : ℝ) * τ / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by sorry
