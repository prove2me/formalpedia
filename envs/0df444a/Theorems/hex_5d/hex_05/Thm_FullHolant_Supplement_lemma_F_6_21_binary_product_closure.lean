-- Prove2me | Theorems.hex_5d.hex_05.Thm_FullHolant_Supplement_lemma_F_6_21_binary_product_closure
-- name    : FullHolant.Supplement.lemma_F_6_21_binary_product_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:34:28.478966+00:00
-- url     : https://prove2.me/theorems/5d0582a4-fecd-40cd-9448-78ffb99d9e78
-- title:
--   Closing two variables of a binary matching product: delete an edge or merge two edges into $B_{k_1}KB_{k_2}^{\mathsf T}$
-- statement:
--   Let $\{(L_k,R_k)\}_{k=1}^d$ be $d$ oriented, pairwise disjoint pairs of variables, and let
--   $$G(x)=\prod_{k=1}^dB_k(x_{L_k},x_{R_k})$$
--   be a product of arbitrary binary signatures $B_k$ on these pairs. Close two variables $a,e$ of $G$ with an arbitrary binary kernel $K$:
--   $$(\partial^K_{ae}G)(x)=\sum_{\alpha,\beta\in\{0,1\}}K(\alpha,\beta)\,G(x_{a\leftarrow\alpha,\,e\leftarrow\beta}).$$
--
--   1. **(two different edges: merge)** If $a=R_{k_1}$ and $e=R_{k_2}$ with $k_1\ne k_2$, then
--   $$(\partial^K_{ae}G)(x)=\bigl(B_{k_1}KB_{k_2}^{\mathsf T}\bigr)(x_{L_{k_1}},x_{L_{k_2}})\prod_{k\ne k_1,k_2}B_k(x_{L_k},x_{R_k}),$$
--   where $(B_{k_1}KB_{k_2}^{\mathsf T})(p,q)=\sum_{\alpha,\beta}B_{k_1}(p,\alpha)K(\alpha,\beta)B_{k_2}(q,\beta)$.
--   2. **(one edge: delete)** If $a=L_{k_1}$ and $e=R_{k_1}$, then
--   $$(\partial^K_{ae}G)(x)=\Bigl(\sum_{\alpha,\beta}K(\alpha,\beta)B_{k_1}(\alpha,\beta)\Bigr)\prod_{k\ne k_1}B_k(x_{L_k},x_{R_k}).$$
--
--   Thus closing two variables of a binary matching product either deletes the closed edge, up to a scalar, or splices the two edges through $a$ and $e$ into the single edge $\{L_{k_1},L_{k_2}\}$. Every other binary factor is unchanged. The resulting matching depends only on which variables are closed and not on the kernel, so phase kernels $K_\pm(s)$ at different phases produce the same matching. This is the fact used in Proposition F.6.21 and Lemma F.6.22. It generalizes the $X$-matching case `lemma_F_6_22_matching_closure`.
--
--   **Formalization Note.** The pairs are given by index maps $L,R:\mathrm{Fin}\,d\to\mathrm{Fin}\,n$ whose $2d$ values are pairwise distinct (injectivity of `Sum.elim L R`); they need not cover all variables. Orientation is arbitrary, so any closed variable can be taken to be an $R$-endpoint after transposing its factor. Bits are Booleans.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.6.21 ('Its contractions cannot have three different matchings: closing variables of a fixed matching deletes an edge or merges two edges, independently of the phase.'), p.F-45 (PDF p.63); proof of Lemma F.6.22 ('a contraction of either displayed block product with a supported xor has unique lifts, except when an entire binary block is closed, in which case only one phase can cancel its scalar'), p.F-45; deletion-and-splicing rule in the proof of Lemma F.9.9, p.F-64.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_21_binary_product_closure {n d : ℕ} (L R : Fin d → Fin n) (hinj : Function.Injective (Sum.elim L R))
    (B : Fin d → Bool → Bool → ℂ) (K : Bool → Bool → ℂ) :
    (∀ k₁ k₂ : Fin d, k₁ ≠ k₂ → ∀ x : Fin n → Bool,
      (∑ α : Bool, ∑ β : Bool, K α β *
        ∏ k, B k (Function.update (Function.update x (R k₁) α) (R k₂) β (L k))
          (Function.update (Function.update x (R k₁) α) (R k₂) β (R k))) =
      (∑ α : Bool, ∑ β : Bool, B k₁ (x (L k₁)) α * K α β * B k₂ (x (L k₂)) β) *
        ∏ k ∈ (Finset.univ.erase k₁).erase k₂, B k (x (L k)) (x (R k))) ∧
    (∀ k₁ : Fin d, ∀ x : Fin n → Bool,
      (∑ α : Bool, ∑ β : Bool, K α β *
        ∏ k, B k (Function.update (Function.update x (L k₁) α) (R k₁) β (L k))
          (Function.update (Function.update x (L k₁) α) (R k₁) β (R k))) =
      (∑ α : Bool, ∑ β : Bool, K α β * B k₁ α β) *
        ∏ k ∈ Finset.univ.erase k₁, B k (x (L k)) (x (R k))) := by sorry

end FullHolant.Supplement
