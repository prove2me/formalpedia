-- Prove2me | Theorems.hex_89.hex_08.Thm_LefebvreVariations_hasse_bound_card_le_five
-- name    : LefebvreVariations.hasse_bound_card_le_five
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:45.423486+00:00
-- url     : https://prove2.me/theorems/890877e6-5d9e-51da-97ea-abaf11535525
-- title:
--   Lefebvre's variations: Hasse's bound for elliptic curves over finite fields with at most 5 elements
-- statement:
--   Let $F$ be a finite field with $q\le5$ elements (so $F\in\{\mathbb{F}_2,\mathbb{F}_3,\mathbb{F}_4,\mathbb{F}_5\}$ up to isomorphism) and let $E$ be an elliptic curve over $F$ given by a Weierstrass equation with non-zero discriminant. Then the number $\#E(F)$ of points, including the point at infinity, satisfies Hasse's bound
--   $$\bigl(q+1-\#E(F)\bigr)^2\ \le\ 4q ,$$
--   equivalently $|\#E(F)-q-1|\le 2\sqrt q$.
--
--   This is the first four field sizes of Hasse's theorem. For $q=2,3,4,5$ the possible point counts are within $\{1,\dots,5\}$, $\{1,\dots,7\}$, $\{1,\dots,9\}$ and $\{2,\dots,10\}$ respectively.
--
--   **Formalization Note** `F : Type*` with `[Field F] [Finite F]` and `Nat.card F ≤ 5`; `E : WeierstrassCurve F` with `[E.IsElliptic]` (non-zero discriminant) and `E.toAffine.Point` is Mathlib's type of points including the point at infinity. The inequality is stated in `ℤ` with `Nat.card F` for `q`, exactly as in the platform's `BSD.hasse_bound`, to which the extra hypothesis `Nat.card F ≤ 5` is added.
--
--   **Why this is a variation.** Special case of the open platform problem ECDLP.hasse_bound (Hasse's bound for elliptic curves over every finite field; BSD.hasse_bound is the same statement in integer form): the same statement with the extra hypothesis Nat.card F at most 5, i.e. the fields F_2, F_3, F_4, F_5. Brute-force checked over F_2, F_3 and F_5 for all Weierstrass equations.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Parent: BSD.hasse_bound (Hasse's bound for every finite field, same integer form) and ECDLP.hasse_bound (open on the platform, equivalent real form with Fintype K and a square root); this statement is the parent's with the extra hypothesis Nat.card F <= 5, a formal special case.
--   Source: H. Hasse, 1933-36 (Hasse's theorem on elliptic curves over finite fields; reference cited from memory). Verified here by brute force: for all Weierstrass equations over F_2 (16 curves), F_3 (162 curves) and F_5 (2500 curves) with non-zero discriminant, the bound (q+1-N)^2 <= 4q holds with 0 violations; F_4 is covered by Hasse's theorem itself.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

/-- Hasse's bound `(q + 1 - #E(𝔽_q))² ≤ 4q` for finite fields with at most five elements (`𝔽₂, 𝔽₃, 𝔽₄, 𝔽₅`), a
special case of `BSD.hasse_bound` and `ECDLP.hasse_bound`. -/
theorem hasse_bound_card_le_five {F : Type*} [Field F] [Finite F] (hF : Nat.card F ≤ 5)
    (E : WeierstrassCurve F) [E.IsElliptic] :
    ((Nat.card F : ℤ) + 1 - Nat.card E.toAffine.Point) ^ 2 ≤ 4 * Nat.card F := by
  sorry

end LefebvreVariations
