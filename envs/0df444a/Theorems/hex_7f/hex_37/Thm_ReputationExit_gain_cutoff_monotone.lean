-- Prove2me | Theorems.hex_7f.hex_37.Thm_ReputationExit_gain_cutoff_monotone
-- name    : ReputationExit.gain_cutoff_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:02:56.62076+00:00
-- url     : https://prove2.me/theorems/7f3764e4-2bc1-5748-90c9-32d0f7359bd2
-- title:
--   Gain against a cutoff: $U=(1+c)F_\theta(\hat\theta(k)\mid x)-c$, increasing in $k$, decreasing in $x$
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3. For a signal cutoff $k$ let $\hat\theta(k)$ be the critical state of the cutoff profile $\mathbf 1\{x'<k\}$: the regime falls ($\theta\le A_k(\theta)$) exactly when $\theta\le\hat\theta(k)$. Write $F_\theta(\cdot\mid x)$ for the posterior CDF of the strength given the signal $x$ and $U(c,k,x)$ for the interim gain from attacking at signal $x$ when the others use the cutoff $k$ and the cost of failure is $c$. Then:
--
--   1. The gain is an affine function of the posterior probability that the regime falls:
--   $$
--   U(c,k,x)=(1+c)\,F_\theta\bigl(\hat\theta(k)\mid x\bigr)-c .
--   $$
--   2. The critical state $\hat\theta(k)$ is nondecreasing in the cutoff $k$.
--   3. Strategic complementarity: for $c\ge-1$, $U(c,k,x)$ is nondecreasing in $k$; the more the others attack, the more attractive attacking is.
--   4. Monotonicity in the signal: for $c\ge-1$, $U(c,k,x)$ is nonincreasing in $x$; higher signals make the dissident more optimistic about the regime's strength (Assumption 3(2)).
--
--   These are the properties of the "monotone (decreasing) supermodular game" invoked in the proof of Proposition 5 (p. 35 of the source). The formula in (1) also gives the cost comparison $U(c',x,y)-U(c,x,y)=(c'-c)[F_\theta(\theta^*(y)\mid x)-1]$ used there.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 5, p. 35 ("finite monotone (decreasing) supermodular game"; U_i(c',x,y) − U_i(c,x,y) = (c'−c)[F_θ(θ*(y)|x) − 1]) and Assumption 3(2), p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter

theorem gain_cutoff_monotone (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    (∀ c k x, G.gain ς c (RegimeGame.cutoff k).1 x = (1 + c) * G.condCdfTheta ς x (θh k) - c) ∧
    Monotone θh ∧
    (∀ c, -1 ≤ c → ∀ x, Monotone (fun k => G.gain ς c (RegimeGame.cutoff k).1 x)) ∧
    (∀ c, -1 ≤ c → ∀ k, Antitone (fun x => G.gain ς c (RegimeGame.cutoff k).1 x)) := by sorry
