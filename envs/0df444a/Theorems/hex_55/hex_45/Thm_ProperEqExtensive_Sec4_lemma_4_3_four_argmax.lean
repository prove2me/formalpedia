-- Prove2me | Theorems.hex_55.hex_45.Thm_ProperEqExtensive_Sec4_lemma_4_3_four_argmax
-- name    : ProperEqExtensive.Sec4.lemma_4_3_four_argmax
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:54:19.166594+00:00
-- url     : https://prove2.me/theorems/55452766-6467-54a7-a6bc-ff8cf486eec6
-- title:
--   Lemma 4.3(4): if $s_{p_j}[\sigma]=1$ then $s_\sigma=s_{p_j}$
-- statement:
--   Let $A\subseteq B$ be sets of pure strategies and $\lambda$ a probability function that is injective on $B$ (no ties). Suppose $m\in A$ maximizes $\lambda$ over all of $B$, and $m'\in A$ maximizes $\lambda$ over $A$. Then
--
--   $$m'=m .$$
--
--   This is the last claim of Lemma 4.3, item 4: "if $s_{p_j}[\sigma]=1$, then $s_\sigma=s_{p_j}$". Here $B=S_{p_j}$ is the set of pure strategies playing to $p_j$ and $A=S_\sigma\subseteq S_{p_j}$ those playing to $\sigma=ja$. The vertex $m=s_{p_j}$ is the highest-probability element of $S_{p_j}$, and the hypothesis $s_{p_j}[\sigma]=1$ means $m\in A$. The paper's argument is "if $s_{p_j}[\sigma]=1$, then $s_{p_j}\in S_\sigma$, so adding the extra constraint $s[\sigma]=1$ does not change this optimal solution". The no-ties assumption is the paper's convention ("assume there are no ties without loss of generality").
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.3 item 4 (second part) and the last sentence of its proof, p. 11 (PDF p. 13).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_four_argmax {α : Type} (A B : Set α) (hAB : A ⊆ B) (lam : α → ℝ)
    (hinj : Set.InjOn lam B) (m m' : α) (hmA : m ∈ A) (hmB : ∀ s ∈ B, lam s ≤ lam m)
    (hm'A : m' ∈ A) (hm' : ∀ s ∈ A, lam s ≤ lam m') : m' = m := by sorry

end ProperEqExtensive.Sec4
