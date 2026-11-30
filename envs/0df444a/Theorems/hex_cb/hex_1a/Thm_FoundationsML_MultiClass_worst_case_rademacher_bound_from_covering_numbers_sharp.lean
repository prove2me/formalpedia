-- Prove2me | Theorems.hex_cb.hex_1a.Thm_FoundationsML_MultiClass_worst_case_rademacher_bound_from_covering_numbers_sharp
-- name    : FoundationsML.MultiClass.worst_case_rademacher_bound_from_covering_numbers_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:43.406498+00:00
-- url     : https://prove2.me/theorems/cb1ac9d4-a08b-508c-8212-bf1a74ad4449
-- title:
--   Theorem 5 (sharp form of the proof): $\mathfrak R_S(F)\le16L\sqrt{c\log2}\,R\,(1+\log_2^{3/2}\frac{\hat Bn\sqrt c}{R})$
-- statement:
--   This is Theorem 5 of Lei, Dogan, Zhou and Kloft in the sharper form delivered by its proof: the worst-case Rademacher complexity bound for multi-class loss classes whose loss is Lipschitz with respect to the $\ell_\infty$-norm. Here it is derived from the entropy-integral form of Dudley's chaining bound together with a covering-number estimate of the shape given by the paper's Theorem 23.
--
--   Let $n,c\ge1$ be integers and let $F\subset\mathbb R^n$ be a nonempty set of vectors $f=(f(\tilde z_1),\dots,f(\tilde z_n))$, the projection of a function class onto a sample. Its empirical Rademacher complexity is
--   $$
--   \mathfrak R_S(F)=\mathbb E_\sigma\sup_{f\in F}\frac1n\sum_{i=1}^n\sigma_if_i ,
--   $$
--   where $\sigma_1,\dots,\sigma_n$ are independent uniform signs. For $\delta>0$ let $\mathcal N_\infty(\delta)$ be the smallest cardinality of a finite $(\delta,\ell_\infty)$-cover of $F$. Let $L,R>0$ and $\hat B\ge0$, and assume:
--
--   1. $\hat B_\Psi:=n^{-1/2}\sup_{f\in F}\|f\|_2\le2e\hat BncL$;
--   2. for every $\epsilon>4LR$ a finite $(\epsilon,\ell_\infty)$-cover of $F$ exists, and
--   $$
--   \log\mathcal N_\infty(\epsilon)\le\frac{16ncL^2R^2}{\epsilon^2}\log\frac{2e\hat BncL}{\epsilon}.
--   $$
--
--   Then
--   $$
--   \mathfrak R_S(F)\le16L\sqrt{c\log2}\,R\Big(1+\log_2^{3/2}\frac{\hat Bn\sqrt c}{R}\Big).
--   $$
--
--   The printed Theorem 5 has $2\hat Bn\sqrt c/R$ inside the logarithm; the last line of its proof ("noting $e\le4\sqrt{\log2}$") gives the argument $\hat Bn\sqrt c/R$ stated here, which is what the proofs of Corollaries 9 and 10 use. In the paper, $F$ is the projection of the loss class $F_{\tau,\Lambda}$ onto the training sample, $R=\mathfrak R_{nc}(\tilde H_\tau)$ is the worst-case Rademacher complexity of the associated linear scalar class, and hypothesis 2 is exactly the conclusion of Theorem 23. The theorem therefore converts the covering-number bound into a Rademacher bound that depends on the number of classes only through $\sqrt c$ and logarithmic factors. Combined with the standard Rademacher generalization bound, it yields Theorem 6 and Corollaries 9 and 10.
--
--   **Formalization Note** The covering number is `sInf` of the achievable cover sizes. The supremum over $F$ is the real `iSup` over the subtype, as in the platform theorem `rademacher_dudley_chaining_linf_covers` (Lemma 22 (c)), and $\log_2^{3/2}$ is `Real.logb 2 (·) ^ (3/2 : ℝ)`.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 6.2, Proof of Theorem 5 (eq. (60) and the final display using e <= 4 sqrt(log 2)), pp. 30-31; Theorem 5 statement p. 12

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem worst_case_rademacher_bound_from_covering_numbers_sharp {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (F : Set (Fin n → ℝ)) (hF : F.Nonempty)
    (L R B : ℝ) (hL : 0 < L) (hR : 0 < R) (hB : 0 ≤ B)
    (hBpsi : ∀ f ∈ F, Real.sqrt ((1 / n) * ∑ i, f i ^ 2) ≤ 2 * Real.exp 1 * B * n * c * L)
    (hcov : ∀ ε > 4 * L * R, ∃ C : Finset (Fin n → ℝ), ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ ε)
    (hlog : let Ncov : ℝ → ℕ := fun δ => sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ δ}
      ∀ ε > 4 * L * R, Real.log (Ncov ε) ≤
        16 * n * c * L ^ 2 * R ^ 2 / ε ^ 2 * Real.log (2 * Real.exp 1 * B * n * c * L / ε)) :
    (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) ≤
      16 * L * Real.sqrt (c * Real.log 2) * R *
        (1 + Real.logb 2 (B * n * Real.sqrt c / R) ^ (3 / 2 : ℝ)) := by sorry

end FoundationsML.MultiClass
