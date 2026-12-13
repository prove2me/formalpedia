-- Prove2me | Theorems.hex_d7.hex_c1.Thm_ElliottHalberstam_exists_norm_LSeries_principal_le
-- name    : ElliottHalberstam.exists_norm_LSeries_principal_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:55:17.293141+00:00
-- url     : https://prove2.me/theorems/d7c19423-ee9c-5a17-8c01-2447eff476f0
-- title:
--   The principal character's L-series near Re s = 1
-- statement:
--   There is $C > 0$ such that for every $q \ge 1$ and every $s$ with $\mathrm{Re}\,s > 1$,
--   $$|L(s,\chi_0)| \le \frac{2}{|s-1|} + C\big(1 + \log(q|s|)\big),$$
--   where $\chi_0$ is the principal character modulo $q$ and $L(s,\chi_0) = \sum_n \chi_0(n)n^{-s}$.
--
--   _Role:_ an input to the 3-4-1 inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L584-L638

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_principal_le :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re →
      ‖LSeries (fun n ↦ (1 : DirichletCharacter ℂ q) (n : ZMod q)) s‖
        ≤ 2 / ‖s - 1‖ + C * (1 + Real.log (q * ‖s‖)) := by sorry
