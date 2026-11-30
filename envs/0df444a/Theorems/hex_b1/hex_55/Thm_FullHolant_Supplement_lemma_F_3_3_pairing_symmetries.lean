-- Prove2me | Theorems.hex_b1.hex_55.Thm_FullHolant_Supplement_lemma_F_3_3_pairing_symmetries
-- name    : FullHolant.Supplement.lemma_F_3_3_pairing_symmetries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:25:13.175178+00:00
-- url     : https://prove2.me/theorems/b1556010-b1e9-5c3e-bbf1-8215fd13e24d
-- title:
--   §F.3.3 — reversing a pair flips the compressed variable; reordering pairs permutes the compressed variables
-- statement:
--   Let $g : \mathbb F_2^{d} \times \mathbb F_2^{d} \to \mathbb C$ be a signature of arity $2d$ whose variables are ordered as $(a_1,\dots,a_d,b_1,\dots,b_d)$ with assignments $(z,w)$, so that the oriented perfect pairing $\pi$ pairs $a_j$ with $b_j$. The compressed signature is
--   $$g_\pi(z) = g(z,\bar z),$$
--   where $\bar z$ is the bitwise complement of $z$, i.e. the restriction of $g$ to opposite pairs.
--
--   1. **Reversing a pair.** For $k \in [d]$, let $g^{(k)}$ be the signature obtained by reversing the orientation of the $k$-th pair, that is, exchanging the variables $a_k$ and $b_k$. Then for every $z$,
--   $$\bigl(g^{(k)}\bigr)_\pi(z) = g_\pi\bigl(z \oplus e_k\bigr),$$
--   so reversing a pair flips the corresponding compressed variable.
--   2. **Reordering pairs.** For a permutation $\tau$ of $[d]$, let $g^{\tau}(z,w) = g(z\circ\tau, w\circ\tau)$ be the signature with the pairs reordered by $\tau$. Then for every $z$,
--   $$\bigl(g^{\tau}\bigr)_\pi(z) = g_\pi(z \circ \tau),$$
--   so reordering pairs permutes the compressed variables.
--
--   Since the affine class $\mathcal A$ and the product-type class $\mathcal P$ are closed under flipping and permuting variables, the condition $g_\pi \in \mathcal C$ does not depend on the orientation or order of the pairs. This is why the tractability predicate may be stated with oriented pairings.
--
--   **Formalization Note.** Assignments are `Fin d → Bool`. The compression is written $g_\pi = $ `gπ g`, defined by `gπ h z = h z (fun j => !z j)`. Reversing pair $k$ is `fun a b => g (update a k (b k)) (update b k (a k))`, and flipping bit $k$ is `update z k (!z k)`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.3.3, end of the discussion after Definition F.3.3 ('Reversing a pair flips the corresponding compressed variable, and reordering pairs permutes the compressed variables. Both operations preserve A and P, so using oriented pairings retains the source condition and its single shared class'), p.F-13 (PDF p.31).

import Mathlib

namespace FullHolant.Supplement

theorem lemma_F_3_3_pairing_symmetries {d : ℕ} (g : (Fin d → Bool) → (Fin d → Bool) → ℂ) :
    let gπ : ((Fin d → Bool) → (Fin d → Bool) → ℂ) → (Fin d → Bool) → ℂ :=
      fun h z => h z (fun j => !z j)
    (∀ (k : Fin d) (z : Fin d → Bool),
      gπ (fun a b => g (Function.update a k (b k)) (Function.update b k (a k))) z =
        gπ g (Function.update z k (!z k))) ∧
    (∀ (τ : Equiv.Perm (Fin d)) (z : Fin d → Bool),
      gπ (fun a b => g (a ∘ τ) (b ∘ τ)) z = gπ g (z ∘ τ)) := by sorry

end FullHolant.Supplement
