-- Prove2me | Theorems.hex_92.hex_5e.Thm_InterferenceDecision_bd_ctmcStationary_dom
-- name    : InterferenceDecision.bd_ctmcStationary_dom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:37.138107+00:00
-- url     : https://prove2.me/theorems/925e3d37-a419-5032-ace9-3ade499af3e5
-- title:
--   Steady states increase stochastically with the birth rates
-- statement:
--   Let $\tau(k)>0$ for $k>0$ and let $b,b'$ be birth rates with $0<b(k)\le b'(k)$ for all $k<K$. Write $\pi_b$ and $\pi_{b'}$ for the steady states of the corresponding birth-death chains on $\{0,\dots,K\}$. Then for every $k$,
--
--   $$\sum_{k'\ge k}\pi_b(k')\;\le\;\sum_{k'\ge k}\pi_{b'}(k').$$
--
--   If moreover $b(k)<b'(k)$ for some $k<K$, then $\pi_b\prec_d\pi_{b'}$ in the strict sense of Definition 5.1 (all tails weakly ordered, at least one strictly).
--
--   Applied to the birth rates $\lambda p_0\le\lambda q_a\le\lambda p_1$ of a positive treatment, this gives $\pi_0\preceq_d\pi_a\preceq_d\pi_1$, the ordering used in Theorem 5.2 and Proposition 3.1.
-- source:
--   Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, proof of Theorem 5.2 (p. 66) and Corollary B.1 (p. 63): pi_0 ≺_d pi_a ≺_d pi_1

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Monotonicity of birth-death stationary laws in the birth rates: if `0 < b(k) ≤ b'(k)` for `k < K`
then `π_b` is (weakly) dominated by `π_{b'}` tail by tail, and strictly (`π_b ≺_d π_{b'}`, Definition 5.1)
if `b(k) < b'(k)` for some `k < K`. -/
theorem bd_ctmcStationary_dom {K : ℕ} (b b' tau : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (hbb : ∀ k : Fin (K + 1), (k : ℕ) < K → b k ≤ b' k)
    (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) :
    (∀ k, tailSum (ctmcStationary b tau) k ≤ tailSum (ctmcStationary b' tau) k) ∧
      ((∃ k : Fin (K + 1), (k : ℕ) < K ∧ b k < b' k) →
        StochDom (ctmcStationary b' tau) (ctmcStationary b tau)) := by sorry

end InterferenceDecision
