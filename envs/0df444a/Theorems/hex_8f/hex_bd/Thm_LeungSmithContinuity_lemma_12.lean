-- Prove2me | Theorems.hex_8f.hex_bd.Thm_LeungSmithContinuity_lemma_12
-- name    : LeungSmithContinuity.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:14.367693+00:00
-- url     : https://prove2.me/theorems/8fbd1426-1f2d-50c1-8040-463cde8f093a
-- title:
--   Lemma 12: a per-copy bound $nc$ on regularized objectives gives $|F(\mathcal N)-F(\mathcal M)|\le c$
-- statement:
--   Let $(P_n)_{n\ge1}$ be nonempty parameter sets and $g_n,h_n:P_n\to\mathbb R$ families with $g_n$ bounded above (in the paper $g_n(p)=f_n(\mathcal N^{\otimes n},p)$, $h_n(p)=f_n(\mathcal M^{\otimes n},p)$). Suppose
--   $$F=\lim_{n\to\infty}\frac1n\sup_{p\in P_n}g_n(p),\qquad G=\lim_{n\to\infty}\frac1n\sup_{p\in P_n}h_n(p)$$
--   (the paper's $F(\mathcal N)$ and $F(\mathcal M)$), and $|g_n(p)-h_n(p)|\le nc$ for every $n\ge1$ and every $p\in P_n$. Then $|F-G|\le c$. In particular this holds with $\sup$ replaced by $\max$.
--
--   Differences from the source:
--   - generalization: $f_n(\mathcal N^n,P^{(n)})$ and $f_n(\mathcal M^n,P^{(n)})$ for a family $\{f_n\}$ evaluated at tensor powers → arbitrary real families $g_n$, $h_n$ on a common parameter type $P_n$; reason: the proof uses only the two families; taking $g_n=f_n(\mathcal N^n,\cdot)$, $h_n=f_n(\mathcal M^n,\cdot)$ gives the lemma
--   - reading: "$F(\mathcal N)=\lim_{n}\frac1n\sup_{P^{(n)}}f_n(\mathcal N^n,P^{(n)})$" (and the same for $\mathcal M$), "$\forall n$" → hypotheses: each $P_n$ ($n\ge1$) nonempty, $g_n$ bounded above (then $h_n$ is too, by the bound $nc$), both limits exist and equal $F$, $G$; the bound assumed for $n\ge1$; reason: the printed formula presupposes real suprema and existing limits; $n=0$ is excluded because $\frac1n$ is undefined there
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Lemma 12, p. 6

import Mathlib

namespace LeungSmithContinuity

open Filter Topology

/-- **Lemma 12** (arXiv:0810.4931v2, Sec. IV, p. 6). If `F(N) = lim_{n→∞} (1/n) sup_{P(n)} f_n(N^n, P(n))`
and `∀n, ∀P(n), |f_n(N^n, P(n)) − f_n(M^n, P(n))| ≤ nc`, then `|F(N) − F(M)| ≤ c`.

Formalization note: `g n p = f_n(N^n, p)` and `h n p = f_n(M^n, p)` are arbitrary real families on a
common parameter type `P n`; the suprema are real numbers (each `P n` nonempty, `g n` bounded
above, hence `h n` too by the bound `nc`) and both limits `F = F(N)`, `G = F(M)` exist, for `n ≥ 1`. The "max" variant is the case
where the suprema are attained. -/
theorem lemma_12 (P : ℕ → Type) (g h : ∀ n, P n → ℝ) (F G c : ℝ)
    (hne : ∀ n, 1 ≤ n → Nonempty (P n))
    (hg : ∀ n, 1 ≤ n → BddAbove (Set.range (g n)))
    (hF : Tendsto (fun n : ℕ => (⨆ p, g n p) / (n : ℝ)) atTop (𝓝 F))
    (hG : Tendsto (fun n : ℕ => (⨆ p, h n p) / (n : ℝ)) atTop (𝓝 G))
    (hc : ∀ n, 1 ≤ n → ∀ p, |g n p - h n p| ≤ (n : ℝ) * c) :
    |F - G| ≤ c := by sorry

end LeungSmithContinuity
