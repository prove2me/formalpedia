-- Prove2me | Theorems.hex_b2.hex_fb.Thm_ElliottHalberstam_exists_norm_LFunction_one_sub_le
-- name    : ElliottHalberstam.exists_norm_LFunction_one_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:56:56.802872+00:00
-- url     : https://prove2.me/theorems/b2fb9706-8aee-52ab-8d2c-64e8fab1f6df
-- title:
--   L(s, χ) is Lipschitz near s = 1
-- statement:
--   There is $C \ge 1$ such that for every $q \ge 1$, every non-principal Dirichlet character $\chi$ modulo $q$, and every $s$ with $1 < \mathrm{Re}\,s \le 2$, $|\mathrm{Im}\,s| \le 1$,
--   $$|L(s,\chi) - L(1,\chi)| \le C\,|s - 1|\,(1 + \log q)^2 .$$
--
--   _Role:_ lets Siegel's lower bound for $L(1,\chi)$ be extended to a neighbourhood of $s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L259-L338

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LFunction_one_sub_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
        ≤ C * ‖s - 1‖ * (1 + Real.log q) ^ 2 := by sorry
