-- Prove2me | Theorems.hex_b1.hex_1a.Thm_HalleyGeometry_cayley_iterate_and_card_poles_split
-- name    : HalleyGeometry.cayley_iterate_and_card_poles_split
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T12:54:12.236817+00:00
-- url     : https://prove2.me/theorems/b11acf90-3736-540c-bb01-ccb17b354bf0
-- title:
--   Cayley conjugacy and an exact Halley pole count over a split finite field
-- statement:
--   Let $F$ be a finite field of odd characteristic with an element $i$ satisfying $i^2=-1$. Write $q=\#F$ and define the homogeneous Halley map for $X^2+1$ by
--   $$H(u,v)=\bigl(u(u^2-3v^2),\,v(3u^2-v^2)\bigr).$$
--
--   For the linear change of coordinates $C_i(u,v)=(u-iv,u+iv)$ and every $k\ge0$, each component of $C_i(H^k(u,v))$ is the corresponding component of $C_i(u,v)$ raised to $3^k$.
--
--   On the projective line $\mathbb P^1(F)$, the number of points that map to infinity under $H^k$ is
--   $$\gcd(3^k,q-1).$$
--   The projective points use the representatives $(a,1)$ for $a\in F$ and $(1,0)$ for infinity. The pole condition is vanishing of the second coordinate of the iterated homogeneous map.
--
--   The Cayley conjugacy for a quadratic polynomial with distinct roots appears in [Amat, Busquier and Plaza, Theorem 4.5](https://doi.org/10.1017/S1446181100003539).
-- source:
--   Amat, Busquier and Plaza, On the Dynamics of a Family of Third-Order Iterative Functions, Theorem 4.5, p. 349 (Cayley conjugacy). The finite-field count is the split case of Lean handoff D9. https://doi.org/10.1017/S1446181100003539

import Mathlib

theorem HalleyGeometry.cayley_iterate_and_card_poles_split {F : Type*} [Field F] [Finite F]
    (i : F) (hi : i ^ 2 = -1) (h₂ : (2 : F) ≠ 0) (k : ℕ) :
    let halley : F × F → F × F := fun x =>
      (x.1 * (x.1 ^ 2 - 3 * x.2 ^ 2), x.2 * (3 * x.1 ^ 2 - x.2 ^ 2))
    let cayley : F × F → F × F := fun x => (x.1 - i * x.2, x.1 + i * x.2)
    let representative : Option F → F × F := fun x =>
      match x with | none => (1, 0) | some a => (a, 1)
    (∀ x : F × F, cayley (halley^[k] x) =
      ((cayley x).1 ^ (3 ^ k), (cayley x).2 ^ (3 ^ k))) ∧
    Nat.card {x : Option F // (halley^[k] (representative x)).2 = 0} =
      Nat.gcd (3 ^ k) (Nat.card F - 1) := by sorry
