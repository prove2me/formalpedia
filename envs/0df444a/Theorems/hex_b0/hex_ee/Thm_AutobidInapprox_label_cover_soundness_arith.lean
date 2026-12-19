-- Prove2me | Theorems.hex_b0.hex_ee.Thm_AutobidInapprox_label_cover_soundness_arith
-- name    : AutobidInapprox.label_cover_soundness_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:22:15.879057+00:00
-- url     : https://prove2.me/theorems/b0ee7f51-ac7a-52fe-9e9b-a83db4fd4037
-- title:
--   Soundness arithmetic of Theorems 3.10 and 3.17: revenue at most $3\delta|E|+\gamma(1-\delta)|E|$
-- statement:
--   This is the parameter arithmetic behind the soundness halves of Theorem 3.10 (revenue, no reserves) and Theorem 3.17 (revenue under reserves set to $\gamma$-approximate signals).
--
--   Let $\delta>0$ and $\varepsilon>0$, let $\gamma\le 1$, and let $|V|,|E|,|\Sigma|\in\mathbb N$ be the numbers of vertices, edges and labels of the label cover instance. Set
--   $$M=\frac{1+\varepsilon}{\delta},$$
--   let $K\in\mathbb R$, and let $\eta$ satisfy condition (14) of the paper:
--   $$\eta\bigl(|V|(|\Sigma|M+K)+5|E||\Sigma|\bigr)\le\delta|E| .$$
--   Let $S$ be the number of edges $e$ with $\bigvee_{\sigma\in\Sigma}(m_{e,\sigma}=M)$, and assume $S\le\delta|E|$ (at most a $\delta$ fraction of the edge constraints can be satisfied). Then
--   $$\eta\bigl(|V|(|\Sigma|M+K)+5|E||\Sigma|\bigr)+\gamma|E|+(1-\gamma)S+\frac{(1+\varepsilon)|E|}{M}\ \le\ 3\delta|E|+\gamma(1-\delta)|E| .$$
--
--   The left-hand side is the revenue upper bound displayed in the proof of Theorem 3.17. For $\gamma=0$ it is the bound (7) used in the proof of Theorem 3.10, and the conclusion becomes $\mathrm{Revenue}\le 3\delta|E|$. For general $\gamma$ it is the final display of the proof of Theorem 3.17, $\mathrm{Revenue}\le 3\delta|E|+\gamma(1-\delta)|E|$, which against the completeness bound $\mathrm{Revenue}\ge|E|$ gives the inapproximability factor $1/(\gamma+\varepsilon)$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 3.10 (p. 28-29, bound (7), condition (14), parameters M=(1+eps)/delta) and proof of Theorem 3.17 (p. 30, final display Revenue <= 3 delta|E| + gamma(1-delta)|E|)

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AutobidInapprox

/-- **Soundness arithmetic in Theorems 3.10 and 3.17** (arXiv:2602.09110v1, pp. 28–30). With
`M = (1+ε)/δ`, `η` obeying (14), at most a `δ` fraction of satisfied edge constraints and
`γ ≤ 1`, the revenue upper bound collapses to `3δ|E| + γ(1−δ)|E|`. -/
theorem label_cover_soundness_arith (δ ε γ : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hγ1 : γ ≤ 1) (nV nE s : ℕ) (M K η S : ℝ) (hM : M = (1 + ε) / δ)
    (hη : η * (nV * (s * M + K) + 5 * nE * s) ≤ δ * nE) (hS : S ≤ δ * nE) :
    η * (nV * (s * M + K) + 5 * nE * s) + γ * nE + (1 - γ) * S + nE * (1 + ε) / M
      ≤ 3 * δ * nE + γ * (1 - δ) * nE := by sorry

end AutobidInapprox
