-- Prove2me | Theorems.hex_73.hex_ca.Thm_FoundationsML_MultiClass_erc_sign_flip_eq
-- name    : FoundationsML.MultiClass.erc_sign_flip_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:05:53.460906+00:00
-- url     : https://prove2.me/theorems/73caccf2-73a1-57e6-b854-67995c8775f9
-- title:
--   Sign-flip invariance of $\widehat{\mathfrak R}_S$
-- statement:
--   Multiplying the Rademacher variables by a fixed sign pattern does not change the empirical Rademacher complexity.
--
--   Let $Z$ be a set, $S=(z_1,\dots,z_m)\in Z^m$ a sample, $G$ a family of functions $g:Z\to\mathbb R$, and $\epsilon=(\epsilon_1,\dots,\epsilon_m)\in\{-1,+1\}^m$ a fixed sign vector. Let $\sigma=(\sigma_1,\dots,\sigma_m)$ be uniform on $\{-1,+1\}^m$. Then
--   $$
--   \mathbb E_\sigma\Bigl[\sup_{g\in G}\frac1m\sum_{i=1}^m\sigma_i\epsilon_i\,g(z_i)\Bigr]=\mathbb E_\sigma\Bigl[\sup_{g\in G}\frac1m\sum_{i=1}^m\sigma_i\,g(z_i)\Bigr]=\widehat{\mathfrak R}_S(G).
--   $$
--
--   This is the observation "since $\epsilon_i\in\{-1,+1\}$, $\sigma_i$ and $\sigma_i\epsilon_i$ admit the same distribution" in the proof of Theorem 9.2. There it is used with $\epsilon_i=2\cdot1_{y_i=y}-1$ to bound the true-label term $\frac1m\mathbb E_\sigma[\sup_h\sum_i\sigma_ih(x_i,y_i)]$ by $k\,\widehat{\mathfrak R}_S(\Pi_1(H))$.
--
--   **Formalization Note.** The expectation over $\sigma$ is the average over all $2^m$ Boolean vectors, matching the platform's `EmpiricalRademacherComplexity`; suprema are real `sSup`s. No boundedness is needed, because the identity holds term by term after reindexing the sign vectors.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 218 (PDF p. 235), proof of Theorem 9.2: 'where eps_i = 2*1_{y_i=y} - 1. Since eps_i in {-1,+1}, we have that sigma_i and sigma_i eps_i admit the same distribution'.

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass
theorem erc_sign_flip_eq {Z : Type*} {m : ℕ} (G : Set (Z → ℝ)) (S : Fin m → Z)
    (ε : Fin m → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * ε i * g (S i)) '' G)
      = EmpiricalRademacherComplexity G S := by sorry

end FoundationsML.MultiClass
