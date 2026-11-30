-- Prove2me | Theorems.hex_a7.hex_a5.Thm_FoundationsML_MultiClass_erc_max_two_le
-- name    : FoundationsML.MultiClass.erc_max_two_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:43:20.85721+00:00
-- url     : https://prove2.me/theorems/a7a5769c-3bd6-4951-bfc0-46f6dfe62fb7
-- title:
--   Lemma 9.1 ($l=2$): $\widehat{\mathfrak R}_S(\max\{F_1,F_2\})\le\widehat{\mathfrak R}_S(F_1)+\widehat{\mathfrak R}_S(F_2)$
-- statement:
--   This is Lemma 9.1 for two hypothesis sets, in the form proved in the book.
--
--   Let $F_1,F_2$ be nonempty families of functions $\mathcal X\to\mathbb R$ uniformly bounded by $M$, let $S=(x_1,\dots,x_m)$ be a sample, and let $G=\{\max\{h_1,h_2\}: h_1\in F_1,\ h_2\in F_2\}$ be the class of pointwise maxima. Then
--   $$
--   \widehat{\mathfrak R}_S(G)\le\widehat{\mathfrak R}_S(F_1)+\widehat{\mathfrak R}_S(F_2).
--   $$
--
--   The book proves this case first and derives the general case $G=\{\max\{h_1,\dots,h_l\}\}$ by recursion. In the proof of Theorem 9.2, Lemma 9.1 bounds the "max term" $\max_y\bigl(h(x,y)-2\rho1_{y=y_i}\bigr)$.
--
--   **Formalization Note.** $\widehat{\mathfrak R}_S$ is the platform's `EmpiricalRademacherComplexity`, and $G$ is `Set.image2` of the pointwise maximum.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 216 (PDF p. 233), Lemma 9.1 and its proof in the case l = 2 (eqs. (9.8)-(9.9)).

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass
theorem erc_max_two_le {X : Type*} {m : ℕ} (F1 F2 : Set (X → ℝ))
    (hF1 : F1.Nonempty) (hF2 : F2.Nonempty) (M : ℝ)
    (hb1 : ∀ f ∈ F1, ∀ x, |f x| ≤ M) (hb2 : ∀ g ∈ F2, ∀ x, |g x| ≤ M) (S : Fin m → X) :
    EmpiricalRademacherComplexity (Set.image2 (fun f g : X → ℝ => fun x => max (f x) (g x)) F1 F2) S
      ≤ EmpiricalRademacherComplexity F1 S + EmpiricalRademacherComplexity F2 S := by sorry

end FoundationsML.MultiClass
