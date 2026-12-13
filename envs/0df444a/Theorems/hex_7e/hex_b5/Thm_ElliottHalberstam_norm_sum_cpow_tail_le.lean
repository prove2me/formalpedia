-- Prove2me | Theorems.hex_7e.hex_b5.Thm_ElliottHalberstam_norm_sum_cpow_tail_le
-- name    : ElliottHalberstam.norm_sum_cpow_tail_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:54:55.039984+00:00
-- url     : https://prove2.me/theorems/7eb599cc-39ac-5c9d-8087-5ea274413bda
-- title:
--   Partial sums of Σ n^{−s} from N + 1
-- statement:
--   For $\mathrm{Re}\,s \ge 1$, $s \ne 1$ and $1 \le N < M$,
--   $$\Big|\sum_{n=N+1}^{M-1}n^{-s}\Big| \le \frac{2}{|s-1|} + |s|\,\frac{2}{\sqrt N}.$$
--
--   _Role:_ the tail estimate for the zeta series near $\mathrm{Re}\,s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L483-L522

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_cpow_tail_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s)‖ ≤ 2 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := by sorry
