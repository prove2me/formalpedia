-- Prove2me | Theorems.hex_87.hex_ec.Thm_FullHolant_Supplement_lemma_F_6_14_walsh_duality
-- name    : FullHolant.Supplement.lemma_F_6_14_walsh_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:32:42.749841+00:00
-- url     : https://prove2.me/theorems/87ecf115-4827-53b0-b9ae-f54a9ed1ca84
-- title:
--   After Lemma F.6.14 — Walsh parity ⇔ complement relation $f(\bar x) = \pm f(x)$
-- statement:
--   Let $g : \mathbb F_2^n \to \mathbb C$ be a tensor in Walsh coordinates, and let
--   $$f(x) = \sum_{y \in \mathbb F_2^n} (-1)^{x\cdot y}\, g(y)$$
--   be its Walsh (Hadamard) transform, where $x \cdot y = |\{k : x_k = y_k = 1\}|$. Write $\bar x$ for the bitwise complement of $x$.
--
--   1. If $g$ is supported on strings of even weight, then $f(\bar x) = f(x)$ for all $x$.
--   2. If $g$ is supported on strings of odd weight, then $f(\bar x) = -f(x)$ for all $x$.
--
--   Thus a single Walsh parity class, the conclusion of Lemma F.6.14, is equivalent in the original coordinates to the complement relation $f(\bar x) = \pm f(x)$. The plus sign corresponds to even parity, the only case in the cyclic subcase. Up to the nonzero normalizing scalar of $P^{\otimes n}$, this transform is the change from Walsh to $K$-coordinates.
--
--   **Formalization Note.** Strings are `Fin n → Bool`, and the transform is written as an explicit sum over all $y$, with $x\cdot y$ the number of common one-coordinates. The complement $\bar x$ enters through $\bar x \cdot y = |\{k : \neg x_k \wedge y_k\}|$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, paragraph after Lemma F.6.14 ('For every f covered by Lemma F.6.14, Walsh duality gives the equivalent complement relation in the K-coordinates, f(x̄) = f(x) or f(x̄) = −f(x), with only the plus sign in the cyclic subcase'), p.F-38 (PDF p.56).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_14_walsh_duality
    {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    ((∀ y, g y ≠ 0 → Even (Finset.univ.filter (fun k => y k = true)).card) →
      ∀ x : Fin n → Bool,
        ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (!x k && y k) = true)).card * g y =
          ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (x k && y k) = true)).card * g y) ∧
    ((∀ y, g y ≠ 0 → ¬ Even (Finset.univ.filter (fun k => y k = true)).card) →
      ∀ x : Fin n → Bool,
        ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (!x k && y k) = true)).card * g y =
          -∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun k => (x k && y k) = true)).card * g y) := by sorry

end FullHolant.Supplement
