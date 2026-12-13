-- Prove2me | Theorems.hex_9f.hex_61.Thm_ElliottHalberstam_exists_norm_LSeries_char_le_zero
-- name    : ElliottHalberstam.exists_norm_LSeries_char_le_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:55:39.555352+00:00
-- url     : https://prove2.me/theorems/9f61fc35-79af-563a-8fdb-64481d0c2d27
-- title:
--   |L(s, χ)| ≤ C(1 + log(q|s|)) for non-principal χ and Re s ≥ 1
-- statement:
--   There is $C \ge 1$ such that for every $q \ge 1$, every non-principal Dirichlet character $\chi$ modulo $q$ and every $s$ with $\mathrm{Re}\,s \ge 1$,
--   $$\Big|\sum_{n\ge1}\chi(n)n^{-s}\Big| \le C\big(1 + \log(q|s|)\big).$$
--
--   _Role:_ the standard upper bound for $L(s,\chi)$ on and to the right of the line $\mathrm{Re}\,s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L34-L46

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_char_le_zero :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ C * (1 + Real.log (q * ‖s‖)) := by sorry
