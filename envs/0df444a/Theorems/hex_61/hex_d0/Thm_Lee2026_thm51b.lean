-- Prove2me | Theorems.hex_61.hex_d0.Thm_Lee2026_thm51b
-- name    : Lee2026.thm51b
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:24:58.392788+00:00
-- url     : https://prove2.me/theorems/61d03a15-0ce2-5f27-8cf9-8b035da34aac
-- title:
--   Theorem 5.1(b): the iterates walk along the projection arc to capture
-- statement:
--   Inequality case, $X$ bounded. Let $\bar x\in X_0$ be feasible ($E\bar x\ge h$) with $\gamma=h-E\bar x\ne0$, $S=\{i:\gamma_i<0\}$, $v^*=\max_C v$, $T=v^*+\delta$ with $\delta>0$, and $0<\mu\le|\gamma_i|/\|\gamma\|^2$ for $i\in S$ (e.g. $\mu=\min_{i\in S}|\gamma_i|/\|\gamma\|^2$). If the arc $t\mapsto\max\{y^k+t\gamma,0\}$, $t\ge0$, lies in $R$ and $y^k_i\le M$ for $i\in S$, then within $\lceil M/(\mu\delta)\rceil$ iterations the run reaches $\hat u(y^k)$, stays there, and $v=v^*$ there (capture).
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Theorem 5.1(b)

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem thm51b {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0) (hfeas : Feasible E h xb) (hγ : h - E xb ≠ 0)
    {vs δ μ M : ℝ}
    (hvs : (∃ ys ∈ orthant d, dualFun X0 hX0 c E h ys = vs) ∧ ∀ u ∈ orthant d, dualFun X0 hX0 c E h u ≤ vs)
    (hδ : 0 < δ) (hμ : 0 < μ)
    (hμle : ∀ i, (h - E xb) i < 0 → μ ≤ |(h - E xb) i| / ‖h - E xb‖ ^ 2)
    {y : ℕ → EuclideanSpace ℝ (Fin d)} {xs : ℕ → EuclideanSpace ℝ (Fin n)} (hrun : IsRun X0 hX0 c E h (vs + δ) y xs) (k : ℕ)
    (harc : ∀ t : ℝ, 0 ≤ t → posPart (y k + t • (h - E xb)) ∈ regionR X0 c E xb)
    (hM : ∀ i, (h - E xb) i < 0 → y k i ≤ M) :
    ∃ t : ℕ, t ≤ ⌈M / (μ * δ)⌉₊ ∧ y (k + t) = slackZero (h - E xb) (y k) ∧
      ∀ j ≥ t, y (k + j) = y (k + t) ∧ dualFun X0 hX0 c E h (y (k + j)) = vs := by sorry

end Lee2026
