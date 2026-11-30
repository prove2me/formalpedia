-- Prove2me | Theorems.hex_ac.hex_e2.Thm_FullHolant_Supplement_lemma_F_6_20_third_support
-- name    : FullHolant.Supplement.lemma_F_6_20_third_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:56:51.468789+00:00
-- url     : https://prove2.me/theorems/ace2c955-0d69-57ad-a6f7-d525070ddcaa
-- title:
--   Lemma F.6.20 (proof) — the third support is the symmetric difference of the other two, a coset of the third pairing
-- statement:
--   This is the local step of Lemma F.6.20 in which the support of the third matching product is identified.
--
--   On four Boolean variables $x_0,x_1,x_2,x_3$, consider the support cosets of the two pairings $\{01,23\}$ and $\{02,13\}$ with offsets $\alpha,\beta,\gamma,\delta\in\mathbb F_2$:
--   $$S_0=\{x:\ x_0\oplus x_1=\alpha,\ x_2\oplus x_3=\beta\},\qquad S_1=\{x:\ x_0\oplus x_2=\gamma,\ x_1\oplus x_3=\delta\}.$$
--   Assume $S_0\cap S_1\neq\emptyset$. Let $S_2\subseteq\mathbb F_2^4$ be a set of four points such that
--   1. $S_2\subseteq S_0\cup S_1$, and
--   2. $S_2\cap S_0\cap S_1=\emptyset$.
--
--   Then
--   $$S_2=S_0\,\triangle\,S_1=\{x:\ x_0\oplus x_3=1\oplus\alpha\oplus\delta,\ \ x_1\oplus x_2=1\oplus\alpha\oplus\gamma\},$$
--   so $S_2$ is the support coset of the third pairing $\{03,12\}$. Moreover the pairwise intersection $S_0\cap S_1$ has exactly two points, so it is a hyperplane of each four-point coset.
--
--   In the proof of Lemma F.6.20, after the common edges and their binary coordinates are removed, three pairwise nonproportional matching products satisfy a linear dependence with nonzero coefficients. Their supports satisfy exactly the two hypotheses above, and this lemma shows that the third matching is the remaining pairing of the four variables.
--
--   **Formalization Note.** Points are functions `Fin 4 → Bool` and $\oplus$ is Boolean `xor`. The third coset is written with its explicit offsets.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('No point can belong to just one support ... the pairwise intersections are hyperplanes and the triple intersection is empty ... After removing their free binary coordinates, S2 is the four-point symmetric difference of the other two local supports. Its matching is the third pairing on the same four variables.'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_20_third_support (α β γ δ : Bool) (S₂ : Finset (Fin 4 → Bool))
    (h01 : ∃ y : Fin 4 → Bool, ((y 0 ^^ y 1) = α ∧ (y 2 ^^ y 3) = β) ∧
      ((y 0 ^^ y 2) = γ ∧ (y 1 ^^ y 3) = δ))
    (hsub : ∀ x ∈ S₂, ((x 0 ^^ x 1) = α ∧ (x 2 ^^ x 3) = β) ∨
      ((x 0 ^^ x 2) = γ ∧ (x 1 ^^ x 3) = δ))
    (hdisj : ∀ x ∈ S₂, ¬ (((x 0 ^^ x 1) = α ∧ (x 2 ^^ x 3) = β) ∧
      ((x 0 ^^ x 2) = γ ∧ (x 1 ^^ x 3) = δ)))
    (hcard : S₂.card = 4) :
    S₂ = univ.filter (fun x : Fin 4 → Bool => (x 0 ^^ x 3) = !(α ^^ δ) ∧ (x 1 ^^ x 2) = !(α ^^ γ)) ∧
    (univ.filter (fun x : Fin 4 → Bool => ((x 0 ^^ x 1) = α ∧ (x 2 ^^ x 3) = β) ∧
      ((x 0 ^^ x 2) = γ ∧ (x 1 ^^ x 3) = δ))).card = 2 := by sorry

end FullHolant.Supplement
