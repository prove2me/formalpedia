-- Prove2me | Theorems.hex_a7.hex_ce.Thm_WernerTwoCopy_eq_7_8
-- name    : WernerTwoCopy.eq_7_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:47.451636+00:00
-- url     : https://prove2.me/theorems/a7ce53d1-b199-58bb-9219-4ddd9b551c78
-- title:
--   Eqs. (7)–(8) — $\mathrm{tr}(xy^*)=y^*x$ and $\|xy^*\|_F^2=\|x\|^2\|y\|^2$
-- statement:
--   For column vectors $x,y\in\mathbb C^N$ the rank-at-most-one matrix $xy^*$ satisfies
--
--   $$
--   \mathrm{tr}(xy^*)=y^*x,\qquad \|xy^*\|_F^2=\|x\|^2\,\|y\|^2 .
--   $$
--
--   The left side of the second identity is a matrix norm, the right side a product of vector norms. These evaluate the trace and the norm of every rank-one term in the proof of Theorem A.
--
--   Differences from the source:
--   - encoding: $N$ a positive integer (Section 5.1) → $N\in\mathbb N$, $N=0$ included; reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Section 5.3, Eqs. (7)–(8), p. 4

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Eqs. (7)–(8)**, arXiv:2607.24309v1, p. 4. For column vectors `x, y ∈ ℂ^N`:
`tr(x y*) = y* x` (7) and `‖x y*‖_F² = ‖x‖² ‖y‖²` (8). -/
theorem eq_7_8 (N : ℕ) (x y : Fin N → ℂ) :
    (outer x y).trace = star y ⬝ᵥ x ∧
    frobSq (outer x y) = vecNormSq x * vecNormSq y := by sorry

end WernerTwoCopy
