-- Prove2me | Theorems.hex_94.hex_46.Thm_WernerTwoCopy_theorem_A
-- name    : WernerTwoCopy.theorem_A
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:37.207176+00:00
-- url     : https://prove2.me/theorems/94468102-28e5-53b5-bdf4-fbcc7da59790
-- title:
--   Theorem A — $\|\mathrm{tr}_1C\|_F^2+\|\mathrm{tr}_2C\|_F^2\le r\|C\|_F^2+\tfrac1r|\mathrm{tr}\,C|^2$ for $\mathrm{rank}\,C\le r$
-- statement:
--   Let $d_1,d_2,r$ be positive integers with $1\le r\le d_1d_2$, and let $C\in M_{d_1d_2}(\mathbb C)$ have rank at most $r$. Then
--
--   $$
--   \|\mathrm{tr}_1(C)\|_F^2+\|\mathrm{tr}_2(C)\|_F^2\le r\,\|C\|_F^2+\frac1r\,|\mathrm{tr}(C)|^2 .
--   $$
--
--   No positive semidefiniteness, hermiticity or normality of $C$ is assumed. At $d_1=d_2=d$ and $r=2$ this is the partial-trace condition of Costa Rico's criterion at $\alpha=-\tfrac12$, which decides the two-copy distillability of Werner states (Corollaries B and C).
--
--   Differences from the source:
--   - encoding: $d_1,d_2$ positive integers → no positivity binder for $d_1,d_2$; reason: $1\le r\le d_1d_2$ already forces $d_1,d_2\ge1$
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Theorem A, Eq. (4), p. 3 (restated p. 9)

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Theorem A** (rank-constrained partial-trace inequality), arXiv:2607.24309v1, p. 3, Eq. (4).
For positive integers `d1, d2, r` with `1 ≤ r ≤ d1 d2` and every complex `C ∈ M_{d1 d2}(ℂ)` of rank at
most `r` (no Hermitian, positivity or normality hypothesis):
`‖tr₁ C‖_F² + ‖tr₂ C‖_F² ≤ r ‖C‖_F² + (1/r) |tr C|²`. -/
theorem theorem_A (d1 d2 r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d1 * d2)
    (C : Matrix (Fin d1 × Fin d2) (Fin d1 × Fin d2) ℂ) (hC : C.rank ≤ r) :
    frobSq (tr1 C) + frobSq (tr2 C) ≤ (r : ℝ) * frobSq C + (1 / (r : ℝ)) * ‖C.trace‖ ^ 2 := by sorry

end WernerTwoCopy
