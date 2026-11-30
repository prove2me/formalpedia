-- Prove2me | Theorems.hex_53.hex_55.Thm_FoundationsML_ModelSelection_monomial_feature_linear_functions_dense_compact
-- name    : FoundationsML.ModelSelection.monomial_feature_linear_functions_dense_compact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:26.330129+00:00
-- url     : https://prove2.me/theorems/5355b52b-2aa5-5f03-99f3-e78a838404f5
-- title:
--   Linear functions of monomial features $w\cdot\Phi(x)$ are dense in $C(K)$, $K\subseteq\mathbb R^d$ compact
-- statement:
--   For monomial features on a compact subset of $\mathbb R^d$, the regularization family $H=\bigcup_{\gamma>0}H_\gamma$ is dense in the continuous functions (Section 4.6).
--
--   Section 4.6 considers $H_\gamma=\{x\mapsto w\cdot\Phi(x):\|w\|\le\gamma\}$ and $H=\bigcup_{\gamma>0}H_\gamma$. It states that "for some choices of $\Phi$ and the high-dimensional space, it can be shown that $H$ is indeed dense in the space of continuous functions over $\mathcal X$".
--
--   Let $\mathcal X=K\subseteq\mathbb R^d$ be compact, and let $\Phi(x)=(x^s)_{s\in\mathbb N^d}$ be the monomial features, $x^s=\prod_{i=1}^dx_i^{s_i}$, with finitely supported weights $w$. Then for every function $f$ continuous on $K$ and every $\varepsilon>0$ there are a finite set $S\subset\mathbb N^d$ of multi-indices and weights $(w_s)_{s\in S}$ such that
--   $$\sup_{x\in K}\Big|f(x)-\sum_{s\in S}w_s\,x^s\Big|<\varepsilon.$$
--
--   Each approximant is $x\mapsto w\cdot\Phi(x)\in H_{\|w\|}$, so $H$ is uniformly dense in $C(K)$ and its approximation error can be made arbitrarily small. This generalizes `polynomial_feature_linear_functions_dense` from intervals to compact subsets of $\mathbb R^d$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 Regularization-based algorithms, density of H = union of H_gamma = {x -> w.Phi(x): ||w|| <= gamma} in the continuous functions (p. 72)

import Mathlib

open Set

namespace FoundationsML.ModelSelection

/-- Density of `H = ⋃_γ H_γ` for monomial features on a compact `K ⊆ ℝ^d` (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.6, p. 72): every function
continuous on `K` is uniformly approximated on `K` by `x ↦ ∑_{s ∈ S} w_s x^s`, a linear function
`w · Φ(x)` of the monomial features `Φ(x) = (x^s)_{s ∈ ℕ^d}` with finitely supported `w`. -/
theorem monomial_feature_linear_functions_dense_compact (d : ℕ) (K : Set (Fin d → ℝ)) (hK : IsCompact K) (f : (Fin d → ℝ) → ℝ)
    (hf : ContinuousOn f K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Fin d →₀ ℕ)) (w : (Fin d →₀ ℕ) → ℝ),
      ∀ x ∈ K, |f x - ∑ s ∈ S, w s * ∏ i, x i ^ s i| < ε := by sorry

end FoundationsML.ModelSelection
