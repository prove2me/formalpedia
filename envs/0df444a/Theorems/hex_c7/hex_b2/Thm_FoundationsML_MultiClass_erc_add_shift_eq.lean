-- Prove2me | Theorems.hex_c7.hex_b2.Thm_FoundationsML_MultiClass_erc_add_shift_eq
-- name    : FoundationsML.MultiClass.erc_add_shift_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:34:34.501166+00:00
-- url     : https://prove2.me/theorems/c7b26c9c-5e63-4556-83ed-1987a7de8b7c
-- title:
--   $\widehat{\mathfrak R}_S(G+c)=\widehat{\mathfrak R}_S(G)$
-- statement:
--   The empirical Rademacher complexity is unchanged when every function of a class is shifted by the same fixed function, because Rademacher variables have mean zero.
--
--   Let $Z$ be a set, $S=(z_1,\dots,z_m)\in Z^m$ a sample, $G$ a nonempty family of functions $g:Z\to\mathbb R$ that is uniformly bounded on the sample ($|g(z_i)|\le M$ for all $g\in G$ and $i$), and $c:Z\to\mathbb R$ any fixed function. Write $G+c=\{z\mapsto g(z)+c(z): g\in G\}$. Then
--   $$
--   \widehat{\mathfrak R}_S(G+c)=\widehat{\mathfrak R}_S(G),\qquad\text{where}\quad \widehat{\mathfrak R}_S(G)=\mathbb E_\sigma\Bigl[\sup_{g\in G}\frac1m\sum_{i=1}^m\sigma_i\,g(z_i)\Bigr].
--   $$
--
--   In the proof of Theorem 9.2 this is applied on $Z=\mathcal X\times\mathcal Y$ with $c(x,y')=-2\rho\,1_{y=y'}$. It removes the label-dependent shift and shows $\mathbb E_\sigma\bigl[\sup_h\sum_i\sigma_i(h(x_i,y)-2\rho 1_{y=y_i})\bigr]=\mathbb E_\sigma\bigl[\sup_h\sum_i\sigma_i h(x_i,y)\bigr]$.
--
--   **Formalization Note.** $\widehat{\mathfrak R}_S$ is the platform's `EmpiricalRademacherComplexity` (an average over all $2^m$ sign vectors of a real `sSup`). The nonemptiness and boundedness hypotheses make every supremum a genuine one.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 219 (PDF p. 236), end of the proof of Theorem 9.2: 'since Rademacher variables are mean zero, we observe that E[sup_h sum sigma_i (h(x_i,y) - 2 rho 1_{y=y_i})] = E[sup_h sum sigma_i h(x_i,y)]'.

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass
theorem erc_add_shift_eq {Z : Type*} {m : ℕ} (G : Set (Z → ℝ)) (hne : G.Nonempty)
    (S : Fin m → Z) (c : Z → ℝ) (hbdd : ∃ M : ℝ, ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    EmpiricalRademacherComplexity ((fun g : Z → ℝ => fun z => g z + c z) '' G) S
      = EmpiricalRademacherComplexity G S := by sorry

end FoundationsML.MultiClass
