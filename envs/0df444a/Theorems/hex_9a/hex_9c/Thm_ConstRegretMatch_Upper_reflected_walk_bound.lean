-- Prove2me | Theorems.hex_9a.hex_9c.Thm_ConstRegretMatch_Upper_reflected_walk_bound
-- name    : ConstRegretMatch.Upper.reflected_walk_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:58:33.358679+00:00
-- url     : https://prove2.me/theorems/9a9c0e14-e9e8-5e3e-a03a-d01040d47d78
-- title:
--   Kingman–Lundberg bound: a reflected walk of the arrivals with drift $\le-\delta$ has $\mathbb E[W_t]\le 2L^2/\delta$ at all times
-- statement:
--   Let agents arrive one per period, of type $i\in\{1,\dots,n\}$ with probability $\lambda_i>0$ ($\sum_i\lambda_i=1$), independently over time, and let $\omega_s$ denote the type of the arrival at time $s+1$. Let $\varphi:\{1,\dots,n\}\to\mathbb R$ be a bounded increment, $|\varphi(i)|\le L$, with negative mean drift
--   $$\sum_i\lambda_i\,\varphi(i)\le-\delta,\qquad 0<\delta\le L .$$
--   Consider the reflected random walk (Lindley recursion) started at $0$:
--   $$W_0=0,\qquad W_{t+1}=\max\{0,\ W_t+\varphi(\omega_t)\}.$$
--   Then for every $t\ge0$,
--   $$\mathbb E[W_t]\le\frac{2L^2}{\delta}.$$
--
--   This is the uniform-in-time form of Kingman's bound for the waiting time of a single-server queue: the bound does not depend on $t$, and it scales like $\delta^{-1}$ when the drift $\delta$ is small. Under general position the deficits of the arrivals in the dual directions of (SPP) have drift of order $-\epsilon$, so reflected walks of this kind have mean of order $\epsilon^{-1}$ at all times; this is the probabilistic ingredient of any $O(\epsilon^{-1})$ bound on the over-demanded queues that holds for all $t$ and not only in stationarity.
--
--   **Formalization Note** The expectation at horizon $t$ is the finite sum `expect lam t` over the first $t$ arrivals. The walk is given by any function $W$ satisfying the recursion, so no auxiliary definition is needed.
-- source:
--   Building block for the corrected proof of the epoch bound (App. D, p. 49) of Kerimov, Ashlagi, Gurvich, Dynamic Matching: Characterizing and Achieving Constant Regret, SSRN 3824407; cf. the mission discussion (Lindley/Kingman bound for the reflected walk Q_2 -> (Q_2 + A_2 - A_1)^+, with mean about 1/(2 epsilon)). Classical references: J. F. C. Kingman, Some inequalities for the queue GI/G/1, Biometrika 49 (1962); F. Lundberg / Cramer-Lundberg exponential tail bound for the maximum of a random walk with negative drift.

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals

namespace ConstRegretMatch.Upper

/-- Uniform-in-time bound for a reflected random walk driven by the i.i.d. arrivals: if the increment
`φ(type)` is bounded by `L` and has mean at most `-δ`, then `𝔼[W_t] ≤ 2L²/δ` for every `t`. -/
theorem reflected_walk_bound {n : ℕ} (lam : Fin n → ℝ) (hlam : IsArrivalRates lam)
    (φ : Fin n → ℝ) (L δ : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L) (hφ : ∀ i, |φ i| ≤ L)
    (hdrift : ∑ i, lam i * φ i ≤ -δ)
    (W : ℕ → (ℕ → Fin n) → ℝ) (hW0 : ∀ ω, W 0 ω = 0)
    (hW : ∀ t ω, W (t + 1) ω = max 0 (W t ω + φ (ω t))) :
    ∀ t, expect lam t (W t) ≤ 2 * L ^ 2 / δ := by sorry

end ConstRegretMatch.Upper
