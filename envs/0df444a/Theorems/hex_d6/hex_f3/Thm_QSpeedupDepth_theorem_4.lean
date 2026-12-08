-- Prove2me | Theorems.hex_d6.hex_f3.Thm_QSpeedupDepth_theorem_4
-- name    : QSpeedupDepth.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:14.298103+00:00
-- url     : https://prove2.me/theorems/d6f3486d-9f2f-58ce-a566-c4b6bad6ecc5
-- title:
--   Theorem 4 (p. 10): parallel quantum algorithms have a heavy variable, E[W_i] ≥ 2^{−Ω(d²)}(t log(1/δ))^{−Ω(d)}
-- statement:
--   There is an absolute constant $C>0$ such that for all $N$ and $t,d\ge1$, every $t$-parallel $d$-round quantum query algorithm $A$ with acceptance probability $f$ and $\delta:=\min\{\Pr[\mathrm{Acc}_f],\Pr[\mathrm{Rej}_f]\}>0$ has a coordinate $i\in[N]$ with
--   $$\mathbb E_x[W_i(x)]\ \ge\ 2^{-C d^2}\,\big(t\,(1+\ln(1/\delta))\big)^{-C d}.$$
--   Here $\mathrm{Acc}_f=\{f\ge 2/3\}$, $\mathrm{Rej}_f=\{f\le1/3\}$ and $W_i(x)=\sum_{r\in[d]}w_i^{(r)}(x)$ is the total query weight of $i$ (Definition 5.4).
--
--   Differences from the source:
--   - reading: log(1/δ) inside the bound → 1 + log(1/δ) (natural log); reason: δ ≤ 1/2 here, so 1 + ln(1/δ) ≤ (1 + 1/ln 2)·ln(1/δ) and the two forms agree up to the absolute constants
--   - reading: 2^{−Ω(d²)}, (·)^{−Ω(d)} → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ := min{Pr[Acc_f], Pr[Rej_f]} (bound degenerates to 0 at δ = 0) → hypothesis 0 < A.deltaAR; reason: at δ = 0 the printed bound is 0 (log(1/δ) = ∞) and the claim is empty, while Lean's log 0 = 0 would turn it into a false claim
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Theorem 4, p. 10

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Theorem 4** (arXiv:2608.19158v1, p. 10). A `t`-parallel `d`-round algorithm with
`δ = min{Pr[Acc_f], Pr[Rej_f]} > 0` has a coordinate with
`E_x[W_i(x)] ≥ 2^{−C d²} · (t (1 + ln(1/δ)))^{−C d}` (`C` absolute). -/
theorem theorem_4 : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ A : ParallelQueryAlg N t d, 0 < A.deltaAR →
      ∃ i : Fin N, (2 : ℝ) ^ (-(C * (d : ℝ) ^ 2)) * ((t : ℝ) * (1 + Real.log (1 / A.deltaAR))) ^ (-(C * d))
        ≤ A.EW i := by sorry

end QSpeedupDepth
