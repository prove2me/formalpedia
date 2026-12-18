-- Prove2me | Theorems.hex_7e.hex_3f.Thm_InterferenceDecision_cr_sigmaUB_ge_term
-- name    : InterferenceDecision.cr_sigmaUB_ge_term
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:47.3643+00:00
-- url     : https://prove2.me/theorems/7e3f39d7-2a5a-588e-9278-8de1c7a065a2
-- title:
--   One-term lower bound for the Cramér–Rao quantity σ²_UB
-- statement:
--   Let the platform satisfy the standing assumptions, let $0<a<1$ and let $k<K$ be a state. Then the Cramér–Rao quantity (38) satisfies
--
--   $$\sigma^2_{UB}\;\ge\;\frac{1}{1-a}\cdot\frac{\varphi_0(k,1)^2}{\varphi_a(k,1)}\cdot(1-\rho_0)^2\cdot p_0(k)\,\frac{\tau(k+1)}{\lambda+\tau(k+1)},$$
--
--   where $\varphi_0(k,1)=\pi_0(k)p_0(k)$, $\varphi_a(k,1)=\pi_a(k)q_a(k)$ and $\rho_0=\sum_k\pi_0(k)p_0(k)$.
--
--   The bound keeps one summand of the control term of (38): from the arrival-chain state $(k,1)$, with probability at least $p_0(k)\tau(k+1)/(\lambda+\tau(k+1))$ a departure occurs before the next arrival and the next customer books, and on that event the squared increment is at least $(1-\rho_0)^2$ because the value function $v(\cdot,0\mid 0)$ is decreasing (Lemma A.1). It reduces Theorem 5.3 to estimates of the steady states.
-- source:
--   Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, proof of Theorem 5.3 (pp. 54-57), Lemma A.1 (p. 56) and (38)

import Mathlib
import Definitions.hex_49.hex_a3.Def_InterferenceDecision_CramerRao

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- One-term lower bound for the Cramér–Rao quantity (38) (proof of Theorem 5.3, pp. 56-57): for a
state `k < K`, the control term of `σ²_UB` at the arrival-chain state `(k, 1)` is at least
`(1/(1−a)) · φ₀(k,1)²/φ_a(k,1) · (1 − ρ₀)² · p₀(k) τ(k+1)/(λ + τ(k+1))`. -/
theorem cr_sigmaUB_ge_term {K : ℕ} (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a)
    (ha1 : a < 1) (k : Fin (K + 1)) (hk : (k : ℕ) < K) :
    (1 / (1 - a)) * ((P.piZ false k * P.p0 k) ^ 2 / (P.piA a k * P.qa a k)) *
        (1 - P.rho false) ^ 2 * (P.p0 k * (P.tau (k + 1) / (P.lam + P.tau (k + 1)))) ≤
      P.sigmaUB a := by sorry

end InterferenceDecision
