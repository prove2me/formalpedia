-- Prove2me | Theorems.hex_ae.hex_6f.Thm_FoundationsML_MultiClass_lp_norm_worst_case_rademacher_complexity_bounds
-- name    : FoundationsML.MultiClass.lp_norm_worst_case_rademacher_complexity_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:34:47.831623+00:00
-- url     : https://prove2.me/theorems/ae6f1112-ede1-57a7-a4b6-a06ca772ab26
-- title:
--   Worst-case Rademacher complexity of $\ell_{2,p}$-constrained linear multi-class classes: $\Lambda B(2n)^{-1/2}c^{-1/\max(2,p)}\le\mathfrak R_{nc}(\tilde H_p)\le\Lambda Bn^{-1/2}c^{-1/\max(2,p)}$
-- statement:
--   This is Proposition 7 of Lei, Dogan, Zhou and Kloft: matching upper and lower bounds, up to a factor $\sqrt2$, on the worst-case Rademacher complexity of the linear scalar-valued class that controls $\ell_p$-norm multi-class SVMs. It exhibits a phase transition at $p=2$.
--
--   Let $x_1,\dots,x_n\in\mathbb R^d$ ($n\ge1$) be feature vectors, $B=\max_i\|x_i\|_2$, $c\ge1$ the number of classes, $p\ge1$, and $\Lambda\ge0$. A hypothesis is $w=(w_1,\dots,w_c)$, $w_j\in\mathbb R^d$, constrained by
--   $$
--   \|w\|_{2,p}=\Big(\sum_{j=1}^c\|w_j\|_2^p\Big)^{1/p}\le\Lambda .
--   $$
--   The set $\tilde S$ consists of the $nc$ block vectors $\tilde\varphi_j(x_i)\in\mathbb R^{d\times c}$, whose $j$-th column is $x_i$ and whose other columns vanish, so that $\langle w,\tilde\varphi_j(x_i)\rangle=\langle w_j,x_i\rangle$. The worst-case Rademacher complexity of $\tilde H_p=\{v\mapsto\langle w,v\rangle:\|w\|_{2,p}\le\Lambda\}$ on $nc$ points is
--   $$
--   \mathfrak R_{nc}(\tilde H_p)=\max_{v^1,\dots,v^{nc}\in\tilde S}\ \frac1{nc}\,\mathbb E_\varepsilon\sup_{\|w\|_{2,p}\le\Lambda}\sum_{k=1}^{nc}\varepsilon_k\langle w,v^k\rangle ,
--   $$
--   where $\varepsilon_1,\dots,\varepsilon_{nc}$ are independent Rademacher signs. Then
--   $$
--   \frac{\Lambda B}{\sqrt{2n}}\,c^{-1/\max(2,p)}\ \le\ \mathfrak R_{nc}(\tilde H_p)\ \le\ \frac{\Lambda B}{\sqrt n}\,c^{-1/\max(2,p)} .
--   $$
--
--   So the complexity decays as $(nc)^{-1/2}$ for $p\le2$, but only as $n^{-1/2}c^{-1/p}$ for $p>2$. Through Theorem 6 of the paper, these estimates give the covering-number-based bounds for $\ell_p$-norm MC-SVMs, with logarithmic dependence on $c$ for $p\le2$.
--
--   **Formalization Note** The $nc$ sample slots are indexed by $\{1..n\}\times\{1..c\}$, and a choice $(v^k)_k$ from $\tilde S$ is a map $V$ from slots to index pairs $(i,j)$. The maximum over choices is expressed as "every $V$ satisfies the upper bound, and some $V$ satisfies the lower bound". The expectation is the average over all $2^{nc}$ sign patterns. The supremum is `⨆` over the subtype of feasible $w$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.4, Proposition 7 (eq. (18)), p. 12; proof in Section 6.3, pp. 32-33

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem lp_norm_worst_case_rademacher_complexity_bounds {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ) :
    let B : ℝ := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => ‖x i‖)
    let rad : (Fin n × Fin c → Fin n × Fin c) → ℝ := fun V =>
      (∑ ε : Fin n × Fin c → Bool,
        ⨆ w : {w : Fin c → EuclideanSpace ℝ (Fin d) // (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ Λ},
          ∑ a, (if ε a then (1 : ℝ) else -1) * inner ℝ (w.1 (V a).2) (x (V a).1)) /
        2 ^ (n * c) / (n * c)
    (∀ V, rad V ≤ Λ * B / Real.sqrt n * (c : ℝ) ^ (-1 / max 2 p)) ∧
    (∃ V, Λ * B / Real.sqrt (2 * n) * (c : ℝ) ^ (-1 / max 2 p) ≤ rad V) := by sorry

end FoundationsML.MultiClass
