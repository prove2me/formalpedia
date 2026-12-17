-- Prove2me | Theorems.hex_a0.hex_1e.Thm_QSpeedupDepth_proposition_A_2
-- name    : QSpeedupDepth.proposition_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:45.272668+00:00
-- url     : https://prove2.me/theorems/a01ed99a-b2f4-58da-8c5a-2032aa63dbff
-- title:
--   Proposition A.2 (p. 48): E[W_i] ≥ Ω(Inf_i(f)/d)
-- statement:
--   There is an absolute $c>0$ such that for every $t$-parallel $d$-round algorithm with acceptance probability $f$ and every $i\in[N]$: $\mathbb E_x[W_i(x)]\ge c\cdot\mathrm{Inf}_i(f)/d$, where $\mathrm{Inf}_i(f)=\mathbb E_x[(f(x)-f(x^{\oplus i}))^2]$.
--
--   Differences from the source:
--   - reading: a d-round quantum query algorithm → a t-parallel d-round algorithm, any t; reason: the proof uses only Equation (8), valid for every t
--   - reading: Ω(Inf_i(f)/d) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Proposition A.2, p. 48

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Proposition A.2** (arXiv:2608.19158v1, p. 48). For a `d`-round (`t`-parallel) algorithm and every
`i ∈ [N]`, `E_x[W_i(x)] ≥ c · Inf_i(f)/d` with `Inf_i(f) = E_x[(f(x) − f(x^{⊕i}))²]` (`c` absolute). -/
theorem proposition_A_2 : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (i : Fin N),
    c * Inf A.acc i / d ≤ A.EW i := by sorry

end QSpeedupDepth
