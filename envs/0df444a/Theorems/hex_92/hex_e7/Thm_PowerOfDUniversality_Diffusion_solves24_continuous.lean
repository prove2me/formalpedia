-- Prove2me | Theorems.hex_92.hex_e7.Thm_PowerOfDUniversality_Diffusion_solves24_continuous
-- name    : PowerOfDUniversality.Diffusion.solves24_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:02:28.289818+00:00
-- url     : https://prove2.me/theorems/92e7a2ea-52e9-589d-b81a-dfcac162b4c3
-- title:
--   Solutions of (2.4) with a continuous driving path are continuous
-- statement:
--   Let $\beta\in\mathbb R$ and $k\ge0$, let $w:[0,\infty)\to\mathbb R$ be a driving path and $x\in\mathbb R^k$ an initial value. Suppose that $(\bar Q,U_1)$ solves the integral equations (2.4) of Theorem 2.4:
--
--   1. $\bar Q_i\equiv0$ for $i\ge k+1$, $\bar Q_i(0)=x_i$, and $\bar Q_1,\dots,\bar Q_k$ and $U_1$ are càdlàg;
--   2. $U_1$ is nonnegative and nondecreasing, $\bar Q_1\le0$, and $\int_0^\infty\mathbf 1[\bar Q_1(t)<0]\,dU_1(t)=0$;
--   3. for all $t\ge0$,
--   $$\begin{aligned}\bar Q_1(t)&=\bar Q_1(0)+\sqrt2\,w(t)-\beta t+\int_0^t(-\bar Q_1(s)+\bar Q_2(s))\,ds-U_1(t),\\ \bar Q_2(t)&=\bar Q_2(0)+U_1(t)-\int_0^t(\bar Q_2(s)-\bar Q_3(s))\,ds,\\ \bar Q_i(t)&=\bar Q_i(0)-\int_0^t(\bar Q_i(s)-\bar Q_{i+1}(s))\,ds,\quad i=3,\dots,k.\end{aligned}$$
--
--   If $w$ is continuous on $[0,\infty)$, then every coordinate $t\mapsto\bar Q_i(t)$ and the regulator $U_1$ are continuous on $[0,\infty)$.
--
--   Since Brownian paths are continuous, the diffusion limit of Theorem 2.4 has continuous sample paths. This is what makes uniform-on-compacts closeness of prelimit processes follow from closeness at finitely many times plus small oscillations.
--
--   **Formalization Note** The hypothesis is `Solves24`. Continuity is `ContinuousOn` on $[0,\infty)$; values at negative times are irrelevant.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, Theorem 2.4, pp. 7-8, eq. (2.4) (stochastic integral equations with regulator U_1, W standard Brownian motion)

import Mathlib
import Definitions.hex_4b.hex_09.Def_PowerOfDUniversality_Diffusion_Limit

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Solutions of (2.4) driven by a continuous path are continuous** (Theorem 2.4,
Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, pp. 7–8). If `(Q̄, U₁)` solves
(2.4) (`Solves24`, with `Q̄₁ ≤ 0` and `∫ 𝟙[Q̄₁ < 0] dU₁ = 0`) for a driving path `w` that is
continuous on `[0, ∞)` — a Brownian path in Theorem 2.4 — then every coordinate `Q̄_i` and the
regulator `U₁` are continuous on `[0, ∞)`: the regulator cannot jump, since a jump would push
`Q̄₁` strictly below `0` at a time charged by `dU₁`. -/
theorem solves24_continuous (β : ℝ) (k : ℕ) (w : ℝ → ℝ) (x : Fin k → ℝ) (Q : ℝ → ℕ → ℝ)
    (U : ℝ → ℝ) (h : Solves24 β k w x Q U) (hw : ContinuousOn w (Ici 0)) :
    (∀ i : ℕ, ContinuousOn (fun s => Q s i) (Ici 0)) ∧ ContinuousOn U (Ici 0) := by
  sorry

end PowerOfDUniversality.Diffusion
