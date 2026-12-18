-- Prove2me | Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec
-- name    : InterferenceDecision.bd_ctmcStationary_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:37.163879+00:00
-- url     : https://prove2.me/theorems/58424e45-7b08-5231-99bf-d65f4c47b25d
-- title:
--   Detailed balance for the birth-death steady state
-- statement:
--   Consider the birth-death generator $Q$ of (1) on the states $\{0,\dots,K\}$, with birth rates $b(k)$ (from $k$ to $k+1$) and death rates $\tau(k)$ (from $k$ to $k-1$). Assume $b(k)>0$ for $k<K$ and $\tau(k)>0$ for $k>0$. Then the steady state $\pi$ (the unique probability vector with $\pi Q=0$) is strictly positive and satisfies the detailed balance equations
--
--   $$\pi(k+1)\,\tau(k+1)=b(k)\,\pi(k),\qquad k=0,\dots,K-1.$$
--
--   This is the basic tool for every comparison of the steady states $\pi_0,\pi_1,\pi_a$ in the paper (Proposition 3.1, Theorems 5.2 and 5.3).
--
--   **Formalization Note** `ctmcStationary b τ` is defined as the unique solution of $\pi Q = 0$, $\sum_{k=0}^K \pi(k) = 1$; the statement includes that this solution exists, is positive, and sums to one.
-- source:
--   Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, Section 3.1 (p. 10) and proof of Proposition 3.1 (p. 59), detailed balance equations

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Detailed-balance characterization of the stationary law of the birth-death generator (1):
with positive birth rates `b(k)` (`k < K`) and positive death rates `τ(k)` (`k > 0`), `π = ctmcStationary b τ`
is a strictly positive probability vector satisfying `π(k+1) τ(k+1) = b(k) π(k)`. -/
theorem bd_ctmcStationary_spec {K : ℕ} (b tau : Fin (K + 1) → ℝ)
    (hb : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < b k) (ht : ∀ k : Fin (K + 1), k ≠ 0 → 0 < tau k) :
    (∀ k, 0 < ctmcStationary b tau k) ∧ ∑ k, ctmcStationary b tau k = 1 ∧
      ∀ k : Fin K, ctmcStationary b tau k.succ * tau k.succ =
        b k.castSucc * ctmcStationary b tau k.castSucc := by sorry

end InterferenceDecision
