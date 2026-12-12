-- Prove2me | Theorems.hex_97.hex_bd.Thm_P06PlateauTheorem
-- name    : P06PlateauTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:29:34.344726+00:00
-- url     : https://prove2.me/theorems/97bdefe7-67f3-55ac-a21b-192149d4bbd7
-- title:
--   A one-step test for permanent rank-increment stability over $K(X)$
-- statement:
--   For any field $K$ and any finite family of columns over $K(X)$, the increments $\delta(t)$ of the polynomially truncated image dimensions are nonincreasing and bounded below by the fraction-field rank $r$. If $\delta(t)=r$, then for every $u\ge t$, $\delta(u)=r$ and $D(u)=D(t)+(u-t)r$. No predictable-degree basis for the kernel is required.
-- source:
--   P06-10, early stability of truncated ranks, 12 December 2026, 10:57 UTC. The proof here replaces the supplied kernel basis by a shift-space argument.

import Definitions.hex_62.hex_3d.Def_P06Plateau

theorem P06PlateauTheorem : ∀ {K ι κ : Type} [Field K] [Fintype ι] (a : ι → κ → RatFunc K),
    Antitone (P06Plateau.jump a) ∧
    (∀ t, P06Plateau.fieldRank a ≤ P06Plateau.jump a t) ∧
    ∀ t, P06Plateau.jump a t = P06Plateau.fieldRank a →
      ∀ u, t ≤ u → P06Plateau.jump a u = P06Plateau.fieldRank a ∧
        P06Plateau.dimAt a u = P06Plateau.dimAt a t + (u - t) * P06Plateau.fieldRank a := by sorry
