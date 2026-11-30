-- Prove2me | Theorems.hex_9f.hex_a7.Thm_FoundationsML_MultiClass_rademacher_average_pointwise_convex_hull_identity
-- name    : FoundationsML.MultiClass.rademacher_average_pointwise_convex_hull_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:14:55.416392+00:00
-- url     : https://prove2.me/theorems/9fa7368e-8e05-5d84-9b9c-7b1acca3176a
-- title:
--   Rademacher averages of the pointwise-limit convex hull: $R_n(\overline{\mathrm{conv}}(\mathcal H))=R_n(\mathcal H)$
-- statement:
--   This is the identity $R_n(\mathcal F)=R_n(\mathcal H)$ used in Koltchinskii and Panchenko's proof of Theorem 12. Here $\mathcal F$ is the convex hull of $\mathcal H$ closed under pointwise limits.
--
--   Let $\mathcal H$ be a set of functions $S\to\mathbb R$. Following the paper, let $\overline{\mathrm{conv}}(\mathcal H)$ be the set of all $f:S\to\mathbb R$ such that, for every $x\in S$,
--   $$
--   f(x)=\lim_{N\to\infty}f_N(x),
--   $$
--   where each $f_N=\sum_{j=1}^{m_N}w^N_jh^N_j$ is a convex combination: $w^N_j\ge0$, $\sum_jw^N_j=1$ and $h^N_j\in\mathcal H$.
--
--   Fix sample points $X_1,\dots,X_n\in S$.
--
--   1. For every coefficient vector $a\in\mathbb R^n$,
--   $$
--   \sup_{f\in\overline{\mathrm{conv}}(\mathcal H)}\Big|\sum_{i=1}^na_if(X_i)\Big|=\sup_{h\in\mathcal H}\Big|\sum_{i=1}^na_ih(X_i)\Big|,
--   $$
--   with suprema taken in $[0,\infty]$.
--
--   2. In particular, the empirical Rademacher averages agree: with $\varepsilon_1,\dots,\varepsilon_n$ i.i.d. uniform signs,
--   $$
--   \mathbb E_\varepsilon\sup_{f\in\overline{\mathrm{conv}}(\mathcal H)}\Big|\frac1n\sum_{i=1}^n\varepsilon_if(X_i)\Big|=\mathbb E_\varepsilon\sup_{h\in\mathcal H}\Big|\frac1n\sum_{i=1}^n\varepsilon_ih(X_i)\Big| .
--   $$
--
--   This is why margin bounds for voting classifiers $f\in\overline{\mathrm{conv}}(\mathcal H)$, such as those produced by boosting and bagging, depend only on the complexity of the base class $\mathcal H$. It extends the finite-convex-combination identity (Mohri, Rostamizadeh and Talwalkar, Lemma 7.4) in two ways: it covers pointwise limits, and it takes absolute values inside the supremum.
--
--   **Formalization Note** The Rademacher expectation is written as the average $2^{-n}\sum_{\varepsilon\in\{\pm1\}^n}$, with signs encoded by `Bool`. The suprema are `ENNReal`-valued, so no boundedness assumption on $\mathcal H$ is needed. The number of terms $m_N$ of the $N$-th combination is arbitrary. This gives the same class as the paper's indexing, where the $N$-th combination has $N$ terms, because a combination can be padded with zero weights.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, p. 25: definition of conv(H) as pointwise limits of convex combinations, and proof of Theorem 12: 'R_n(F) = E||n^{-1} sum eps_i delta_{X_i}||_F = E sup{|n^{-1} sum eps_i f_N(X_i)| : ...} = E||n^{-1} sum eps_i delta_{X_i}||_H = R_n(H)'

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FoundationsML.MultiClass

open Filter Topology
theorem rademacher_average_pointwise_convex_hull_identity {S : Type} (H : Set (S → ℝ)) (n : ℕ) (X : Fin n → S) :
    let C : Set (S → ℝ) := {f | ∃ fN : ℕ → S → ℝ,
        (∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x))) ∧
        ∀ N, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, h j ∈ H) ∧ fN N = ∑ j, w j • h j}
    (∀ a : Fin n → ℝ,
      (⨆ f ∈ C, ENNReal.ofReal |∑ i, a i * f (X i)|) =
        ⨆ h ∈ H, ENNReal.ofReal |∑ i, a i * h (X i)|) ∧
    ((2 ^ n : ENNReal)⁻¹ * ∑ ε : Fin n → Bool,
        ⨆ f ∈ C, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, (if ε i then (1 : ℝ) else -1) * f (X i)|) =
      (2 ^ n : ENNReal)⁻¹ * ∑ ε : Fin n → Bool,
        ⨆ h ∈ H, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, (if ε i then (1 : ℝ) else -1) * h (X i)| := by sorry

end FoundationsML.MultiClass
