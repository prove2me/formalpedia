-- Prove2me | Theorems.hex_d5.hex_06.Thm_WernerTwoCopy_lemma_6_4
-- name    : WernerTwoCopy.lemma_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:51.408969+00:00
-- url     : https://prove2.me/theorems/d50606d4-76dd-5afb-a6d7-732851ab8bb4
-- title:
--   Lemma 6.4 — $\|\Phi(xy^*)\|^2\le\|x\|^2\|y\|^2+|y^*x|^2$
-- statement:
--   For every $x,y\in\mathbb C^{d_1}\otimes\mathbb C^{d_2}$,
--
--   $$
--   \|\Phi(xy^*)\|^2\le\|x\|^2\|y\|^2+|y^*x|^2 ,
--   $$
--
--   equivalently
--
--   $$
--   \|\mathrm{tr}_1(xy^*)\|_F^2+\|\mathrm{tr}_2(xy^*)\|_F^2\le\|xy^*\|_F^2+|\mathrm{tr}(xy^*)|^2 .
--   $$
--
--   This is Theorem A for rank one; it bounds the diagonal and the cross terms in the proof of Theorem A.
--
--   Differences from the source:
--   - encoding: $\|\Phi(xy^*)\|^2$ → $\|\mathrm{tr}_1(xy^*)\|_F^2+\|\mathrm{tr}_2(xy^*)\|_F^2$; reason: this is the norm (27) induced by the pairing (26)
--   - encoding: $d_1,d_2$ positive integers (Sections 5.1, 5.5) → $d_1,d_2\in\mathbb N$, $0$ included; reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Lemma 6.4, Eqs. (31)–(32), p. 7

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Lemma 6.4** (rank-one partial-trace inequality), arXiv:2607.24309v1, p. 7. For every
`x, y ∈ ℂ^{d1} ⊗ ℂ^{d2}`: `‖Φ(x y*)‖² ≤ ‖x‖² ‖y‖² + |y* x|²` (31), equivalently
`‖tr₁(x y*)‖_F² + ‖tr₂(x y*)‖_F² ≤ ‖x y*‖_F² + |tr(x y*)|²` (32). -/
theorem lemma_6_4 (d1 d2 : ℕ) (x y : Fin d1 × Fin d2 → ℂ) :
    frobSq (tr1 (outer x y)) + frobSq (tr2 (outer x y)) ≤
        vecNormSq x * vecNormSq y + ‖star y ⬝ᵥ x‖ ^ 2 ∧
    frobSq (tr1 (outer x y)) + frobSq (tr2 (outer x y)) ≤
        frobSq (outer x y) + ‖(outer x y).trace‖ ^ 2 := by sorry

end WernerTwoCopy
