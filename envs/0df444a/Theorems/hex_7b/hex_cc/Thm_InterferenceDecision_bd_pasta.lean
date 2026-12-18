-- Prove2me | Theorems.hex_7b.hex_cc.Thm_InterferenceDecision_bd_pasta
-- name    : InterferenceDecision.bd_pasta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:47.002809+00:00
-- url     : https://prove2.me/theorems/7bcc0877-5e02-5221-88bc-2869a73ba9e4
-- title:
--   PASTA: the steady state is invariant for the customer-seen chain
-- statement:
--   Let the platform satisfy the standing assumptions, and let customers book with probability $q(k)$ in state $k$, where $q(k)>0$ for $k<K$ and $q(K)=0$. Let $\pi$ be the steady state of the birth-death chain with birth rates $\lambda q(k)$ and death rates $\tau(k)$. If a customer sees the state distribution $\pi$, then after the booking step (48) and the interarrival evolution (50), the next customer again sees $\pi$:
--
--   $$\sum_{m}\pi^{\dagger}(m)\,M(m,k')=\pi(k'),\qquad \pi^{\dagger}(m)=\pi(m)(1-q(m))+\pi(m-1)q(m-1),$$
--
--   where $M=\lambda(\lambda I-D)^{-1}$ is the interarrival kernel of the pure-death generator $D$.
--
--   This is the "Poisson arrivals see time averages" property: it identifies the stationary law of the state seen by arriving customers with $\pi$, and gives the steady state $\varphi(k,y)=\pi(k)q(k)^y(1-q(k))^{1-y}$ of the arrival chain.
-- source:
--   Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, Appendix B.3, recursion (48)-(50) (pp. 62-64), PASTA (p. 53)

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- PASTA for the customer-seen chain: if customers book with probability `q(k)` (`q(k) > 0` for `k < K`,
`q(K) = 0`), the steady state `π` of the birth-death chain with birth rates `λ q(k)` is invariant for one
customer step (48)-(50): booking step followed by the interarrival kernel `M`. -/
theorem bd_pasta {K : ℕ} (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ)
    (hq : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < q k) (hqK : q (Fin.last K) = 0) (k' : Fin (K + 1)) :
    ∑ m, Platform.bookStep (ctmcStationary (fun k => P.lam * q k) P.tau) q m * P.interKernel m k' =
      ctmcStationary (fun k => P.lam * q k) P.tau k' := by sorry

end InterferenceDecision
