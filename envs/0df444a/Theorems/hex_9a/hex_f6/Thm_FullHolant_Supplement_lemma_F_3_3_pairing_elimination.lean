-- Prove2me | Theorems.hex_9a.hex_f6.Thm_FullHolant_Supplement_lemma_F_3_3_pairing_elimination
-- name    : FullHolant.Supplement.lemma_F_3_3_pairing_elimination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:49:28.415069+00:00
-- url     : https://prove2.me/theorems/9af67e23-5828-56e2-a796-346f8853bd23
-- title:
--   §F.3.3 — eliminating the disequality factors: $\sum_w R_\pi g(z,w) = g_\pi(z)$ and $R_\pi g(z,w) = g_\pi(z)\prod_j X(z_j,w_j)$
-- statement:
--   Let $g$ be an arity-$2d$ EO signature, with its variables reordered along an oriented perfect pairing $\pi$ as $(a_1,\dots,a_d,b_1,\dots,b_d)$, and write assignments as $(z,w) \in \mathbb F_2^d \times \mathbb F_2^d$. Let $X(u,v) = [u \ne v]$ be the binary disequality, and let
--   $$g_\pi(z) = g(z, \bar z), \qquad \bar z = (1 - z_1, \dots, 1 - z_d),$$
--   be the compressed signature induced by $\pi$.
--
--   1. **Elimination.** For every $z \in \mathbb F_2^d$,
--   $$\sum_{w \in \mathbb F_2^d} g(z,w) \prod_{j=1}^d X(z_j, w_j) = g_\pi(z).$$
--   2. **Factorization of the full restriction.** For all $z, w$,
--   $$R_\pi g(z,w) := g(z,w)\prod_{j=1}^d X(z_j,w_j) = g_\pi(z) \prod_{j=1}^d X(z_j,w_j).$$
--
--   These identities compare the two forms of the opposite-pair restriction behind the affine and product-type EO classes. Adding the disequality factors takes $g_\pi$ to $R_\pi g$, and summing out $w$ recovers $g_\pi$ from $R_\pi g$. Both directions are used to show that $g_\pi \in \mathcal C \iff R_\pi g \in \mathcal C$ for $\mathcal C \in \{\mathcal A, \mathcal P\}$ in Definition F.3.3.
--
--   **Formalization Note.** $g$ is a function of two strings in $\mathrm{Bool}^d$, and $X(u,v)$ is the indicator `if u ≠ v then 1 else 0`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.3.3, after Definition F.3.3 ('The full restriction, extended by zero away from opposite pairs, is R_π g(z,w) := g(z,w) ∏_j X(z_j,w_j) = g_π(z) ∏_j X(z_j,w_j) ... Conversely, Σ_{w∈F_2^d} R_π g(z,w) = g_π(z): each factor X(z_j,w_j) admits exactly one value of w_j.'), p.F-13 (PDF p.31).

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic

open Finset

namespace FullHolant.Supplement

theorem lemma_F_3_3_pairing_elimination :
    (∀ (d : ℕ) (g : (Fin d → Bool) → (Fin d → Bool) → ℂ) (z : Fin d → Bool),
      ∑ w, g z w * ∏ j, (if z j ≠ w j then (1 : ℂ) else 0) = g z (fun j => !z j)) ∧
    (∀ (d : ℕ) (g : (Fin d → Bool) → (Fin d → Bool) → ℂ) (z w : Fin d → Bool),
      g z w * ∏ j, (if z j ≠ w j then (1 : ℂ) else 0) =
        g z (fun j => !z j) * ∏ j, (if z j ≠ w j then (1 : ℂ) else 0)) := by sorry

end FullHolant.Supplement
