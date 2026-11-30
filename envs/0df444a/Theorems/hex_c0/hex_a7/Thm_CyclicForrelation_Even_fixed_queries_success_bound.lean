-- Prove2me | Theorems.hex_c0.hex_a7.Thm_CyclicForrelation_Even_fixed_queries_success_bound
-- name    : CyclicForrelation.Even.fixed_queries_success_bound
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T16:55:29.989659+00:00
-- url     : https://prove2.me/theorems/c0a74f61-b021-4472-8227-7b281c06c3f8
-- title:
--   Theorem 4 proof, Eq. (13) — a fixed query list recovers $\sigma$ on Construction 2 w.p. $\le\frac12+\frac12(q/m)^m/N^{m-1}$
-- statement:
--   Let $n\in\mathbb N$, $N=2^n$, $m\ge2$ and $\varepsilon<1$. Draw the seed of Construction 2 uniformly: shifts $t_1,\dots,t_{m-1}\in\mathbb F_2^n$, sign functions $A_1,\dots,A_{m-1}$, and a sign $\sigma\in\{\pm1\}$. This yields the oracle tuple $f_{2j-1}=\chi_{t_{j-1}+t_j}$, $f_{2j}=A_j$ for $j<m$, and $f_{2m}(x)=\sigma\prod_jA_j(x+t_j)$. Fix any list $L$ of at most $q$ queries $(j,x)$ and any real-valued postprocessing $g$ of the ordered answer list. Then
--   $$\Pr_{\text{seed}}\Big[\,\big|g(\text{answers of }L)-\sigma\big|\le\varepsilon\,\Big]\ \le\ \frac12+\frac12\cdot\frac{(q/m)^m}{N^{m-1}} .$$
--
--   This is the deterministic heart of the bound (13)–(14) in the proof of Theorem 4. Let $Q_{2j}$ be the set of points at which $L$ queries $f_{2j}$, and let $C$ be the $m$-way collision event that some queried $y\in Q_{2m}$ has $y+t_j\in Q_{2j}$ for all $j<m$. Off $C$, every queried value of $f_{2m}$ involves an unqueried entry of some $A_j$, so the answers are independent of $\sigma$. Since $\varepsilon<1$, an $\varepsilon$-approximation of $\sigma$ determines $\sigma$, giving success probability at most $\frac12\Pr[\neg C]+\Pr[C]$. Finally, $\Pr[C]\le\prod_j|Q_{2j}|/N^{m-1}\le (q/m)^m/N^{m-1}$ by a union bound over collision tuples and AM–GM.
--
--   **Formalization Note** Probabilities over the uniform seed are written as counts over the finite seed type `MultiShiftSeed n m`. Oracles and the list use zero-based indices: even zero-based indices are the character oracles, and odd ones are the $A_j$ and the final oracle.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 2.1, proof of Theorem 4, pp. 11–12: collision event C, Eq. (13), the bound Pr[success] ≤ 1/2 + Pr[C]/2 and footnote 5 (case B ≡ σ).

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- Deterministic core of Eqs. (13)–(14): for a fixed list L of at most q queries and any
postprocessing g, the fraction of Construction 2 seeds on which g(answers) is ε-close to the
hidden sign σ (with ε < 1) is at most 1/2 + (q/m)^m / (2 N^(m-1)). -/
theorem fixed_queries_success_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε1 : ε < 1) (q : ℕ)
    (L : List (Fin (2 * m) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    (((Finset.univ.filter (fun s : MultiShiftSeed n m =>
        |g (L.map (fun p => constructionTwo s p.1 p.2)) - signValue s.2.2| ≤ ε)).card : ℕ) : ℝ) ≤
      (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
        (Fintype.card (MultiShiftSeed n m) : ℝ) := by sorry

end CyclicForrelation.Even
