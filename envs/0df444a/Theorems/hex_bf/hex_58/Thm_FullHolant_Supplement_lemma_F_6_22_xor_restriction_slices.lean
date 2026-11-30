-- Prove2me | Theorems.hex_bf.hex_58.Thm_FullHolant_Supplement_lemma_F_6_22_xor_restriction_slices
-- name    : FullHolant.Supplement.lemma_F_6_22_xor_restriction_slices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:56:54.612312+00:00
-- url     : https://prove2.me/theorems/bf5833c4-763a-57c4-8566-0196c80235a7
-- title:
--   Lemma F.6.22 (proof) — complement-closed contractions make both slices of an $x_i\oplus x_j$ restriction nonzero together
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$, fix distinct variables $i,j$ and a bit $\xi$, and let
--   $$R(x)=[x_i\oplus x_j=\xi]\,F(x)$$
--   be the restriction of $F$ to $x_i\oplus x_j=\xi$. Its two slices are
--   $$A=F^{0,\xi}_{ij}=F|_{x_i=0,\,x_j=\xi},\qquad B=F^{1,1-\xi}_{ij}=F|_{x_i=1,\,x_j=1-\xi}.$$
--   Let $a,b$ be two further variables, distinct from each other and from $i,j$, and let $S$ be a set of phases containing two distinct elements. For a bit $e$ and a phase $s$, the closure of $a,b$ with the xor-$e$ kernel at phase $s$ is
--   $$c_{e,s}(y)=R(y_{a\leftarrow0,\,b\leftarrow e})+s\,R(y_{a\leftarrow1,\,b\leftarrow1\oplus e}).$$
--   Assume that every such contraction has complement-closed support: whenever $s\in S$ and $c_{e,s}(y)\ne0$, also $c_{e,s}(\bar y)\ne0$, where $\bar y$ is the bitwise complement.
--
--   Then $A\ne0$ if and only if $B\ne0$.
--
--   In the proof of Lemma F.6.22, every nonzero contraction is a binary matching product, whose support is a matching coset and hence closed under complement. The lemma shows that each nonzero restriction to $x_i\oplus x_j=\xi$ has both slices nonzero. This is used to restore the block containing $i,j$ with both coefficients nonzero.
--
--   **Formalization Note.** Bits are Booleans and residual strings are represented by full strings with coordinates $a,b$ overwritten. The complement-closure hypothesis is imposed for every residual string $y$ and every kernel parity $e$; only the parity $e=z_a\oplus z_b$ of a supported string $z$ is used in the proof.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.22 ('fix variables i, j, and for each ξ ∈ {0, 1} consider the restriction to x_i ⊕ x_j = ξ ... Its two slices are A = F^{0,ξ}_{ij}, B = F^{1,1−ξ}_{ij}. Exactly one of A, B cannot be nonzero. Indeed, if A ≠ 0 and B = 0, take a supported string of A, close any two dangling edges with its supported xor, and choose a phase avoiding cancellation of the projected string. The resulting nonzero contraction has complement-closed support. Its complementary string would require an assignment in B, a contradiction. The case A = 0, B ≠ 0 is identical.'), p.F-45 (PDF p.63).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_22_xor_restriction_slices {n : ℕ} (F : (Fin n → Bool) → ℂ) (i j a b : Fin n) (ξ : Bool)
    (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    (S : Set ℂ) (s₁ s₂ : ℂ) (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hs : s₁ ≠ s₂)
    (hcc : ∀ (e : Bool) (s : ℂ), s ∈ S → ∀ y : Fin n → Bool,
      ((if ((Function.update (Function.update y a false) b e) i ^^
            (Function.update (Function.update y a false) b e) j) = ξ
          then F (Function.update (Function.update y a false) b e) else 0) +
        s * (if ((Function.update (Function.update y a true) b (!e)) i ^^
            (Function.update (Function.update y a true) b (!e)) j) = ξ
          then F (Function.update (Function.update y a true) b (!e)) else 0)) ≠ 0 →
      ((if ((Function.update (Function.update (fun k => !y k) a false) b e) i ^^
            (Function.update (Function.update (fun k => !y k) a false) b e) j) = ξ
          then F (Function.update (Function.update (fun k => !y k) a false) b e) else 0) +
        s * (if ((Function.update (Function.update (fun k => !y k) a true) b (!e)) i ^^
            (Function.update (Function.update (fun k => !y k) a true) b (!e)) j) = ξ
          then F (Function.update (Function.update (fun k => !y k) a true) b (!e)) else 0)) ≠ 0) :
    (∃ x : Fin n → Bool, x i = false ∧ x j = ξ ∧ F x ≠ 0) ↔
      (∃ x : Fin n → Bool, x i = true ∧ x j = !ξ ∧ F x ≠ 0) := by sorry

end FullHolant.Supplement
