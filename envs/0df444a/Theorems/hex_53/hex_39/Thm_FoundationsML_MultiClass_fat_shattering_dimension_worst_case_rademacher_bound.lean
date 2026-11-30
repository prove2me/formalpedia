-- Prove2me | Theorems.hex_53.hex_39.Thm_FoundationsML_MultiClass_fat_shattering_dimension_worst_case_rademacher_bound
-- name    : FoundationsML.MultiClass.fat_shattering_dimension_worst_case_rademacher_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:55.851101+00:00
-- url     : https://prove2.me/theorems/53397ea5-6c24-5042-a26f-4f46cc5e2252
-- title:
--   $\epsilon>2\mathfrak R_n(F)\Rightarrow\operatorname{fat}_\epsilon(F)<16n\,\epsilon^{-2}\mathfrak R_n^2(F)$ (fat-shattering vs. worst-case Rademacher complexity)
-- statement:
--   This is Lemma 22 (b) of Lei, Dogan, Zhou and Kloft, a classical fact (attributed in the paper to Rakhlin–Sridharan–Tewari and Srebro–Sridharan–Tewari): a small worst-case Rademacher complexity forces a small fat-shattering dimension. It is the first step in the paper's covering-number bound (Theorem 23): Rademacher complexity controls fat-shattering dimension, which controls $\ell_\infty$-covering numbers (Lemma 22 (a)).
--
--   Let $F$ be a class of real-valued functions on a set $\tilde Z$, uniformly bounded: $|f(z)|\le B$ for all $f\in F$, $z\in\tilde Z$. For $n\ge1$ the worst-case Rademacher complexity is
--   $$
--   \mathfrak R_n(F)=\sup_{S'=(\tilde z_1,\dots,\tilde z_n)\in\tilde Z^n}\ \mathbb E_\sigma\sup_{f\in F}\frac1n\sum_{i=1}^n\sigma_if(\tilde z_i),
--   $$
--   where $\sigma_1,\dots,\sigma_n$ are independent uniform random signs. Points $\tilde z_1,\dots,\tilde z_D$ are $\epsilon$-shattered by $F$ if there are witnesses $s_1,\dots,s_D\in\mathbb R$ such that for every sign pattern $\delta\in\{\pm1\}^D$ some $f\in F$ satisfies
--   $$
--   \delta_i\big(f(\tilde z_i)-s_i\big)\ \ge\ \epsilon/2\qquad(i=1,\dots,D).
--   $$
--   The fat-shattering dimension $\operatorname{fat}_\epsilon(F)$ is the largest such $D$.
--
--   **Statement.** Let $\epsilon>0$ with $\epsilon>2\mathfrak R_n(F)$. Then every $\epsilon$-shattered set of $D\ge1$ points satisfies
--   $$
--   D\ <\ \frac{16\,n}{\epsilon^2}\,\mathfrak R_n^2(F).
--   $$
--   In particular $\operatorname{fat}_\epsilon(F)<16n\epsilon^{-2}\mathfrak R_n^2(F)$ whenever $\operatorname{fat}_\epsilon(F)\ge1$.
--
--   **Formalization Note** The fat-shattering bound is stated for every shattered set of size $D\ge1$; this is equivalent to the bound on the largest one. The case $D=0$ is excluded because the strict inequality can fail there, e.g. for $F=\{0\}$, where $\operatorname{fat}_\epsilon(F)=0=\mathfrak R_n(F)$. Uniform boundedness ensures that all suprema are finite, so that the real-valued `iSup` is the genuine supremum. Expectations over signs are averages over all $2^n$ sign vectors.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 6.2, Definition 4 and Lemma 22 (b), p. 29 (worst-case RC defined on p. 7); attributed there to Rakhlin-Sridharan-Tewari (PTRF 2014) and Srebro-Sridharan-Tewari (NIPS 2010)

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem fat_shattering_dimension_worst_case_rademacher_bound {Z : Type} (F : Set (Z → ℝ)) (B : ℝ) (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B)
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    let Rn : ℝ := ⨆ z : Fin n → Z, (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        ⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (z i)
    2 * Rn < ε →
    ∀ (D : ℕ) (x : Fin D → Z) (s : Fin D → ℝ), 1 ≤ D →
      (∀ δ : Fin D → Bool, ∃ f ∈ F, ∀ i, (if δ i then (1 : ℝ) else -1) * (f (x i) - s i) ≥ ε / 2) →
      (D : ℝ) < 16 * n * Rn ^ 2 / ε ^ 2 := by sorry

end FoundationsML.MultiClass
