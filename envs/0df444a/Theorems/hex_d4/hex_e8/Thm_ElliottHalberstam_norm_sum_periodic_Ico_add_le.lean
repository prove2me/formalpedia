-- Prove2me | Theorems.hex_d4.hex_e8.Thm_ElliottHalberstam_norm_sum_periodic_Ico_add_le
-- name    : ElliottHalberstam.norm_sum_periodic_Ico_add_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:53:47.090315+00:00
-- url     : https://prove2.me/theorems/d4e82577-83c2-514b-be98-3f5f4addb45e
-- title:
--   Partial sums of a periodic mean-zero sequence over an interval are at most q
-- statement:
--   Let $f : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ with $\sum_i f(i) = 0$ and $|f(i)| \le 1$. Then for $a, L \in \mathbb{N}$,
--   $$\Big|\sum_{n=a}^{a+L-1}f(n \bmod q)\Big| \le q .$$
--
--   _Role:_ the input for bounding Dirichlet series of periodic sequences near $\mathrm{Re}\,s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L55-L72

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_periodic_Ico_add_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a L : ℕ) : ‖∑ n ∈ Ico a (a + L), f (n : ZMod q)‖ ≤ q := by sorry
