-- Prove2me | Theorems.hex_ca.hex_b8.Thm_WeilConjectures_PoincareDuality_TrC2_kap_natural
-- name    : WeilConjectures.PoincareDuality.TrC2.kap_natural
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:15.875441+00:00
-- url     : https://prove2.me/theorems/cab86cfa-6ff6-5643-bda2-9c10c7a578ca
-- title:
--   Naturality of the comparison of constant sheaves on a cover
-- statement:
--   Let $i:Z\to\bar X$ be a closed immersion with open complement $U$, $f:X''\to\bar X$, and $U''=U\times_{\bar X}X''$. The isomorphisms $\kappa_M$ between the constant sheaf $M_{U''}$ and the restriction of $M_U$ to $U''$ are natural in the abelian group $M$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Duality inputs transported along a finite étale cover”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_c8.Def_WeilConjectures_PoincareDuality_CurveDualityTrace

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TrC2
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

theorem WeilConjectures.PoincareDuality.TrC2.kap_natural {M M' : Ab.{1}} (g : M ⟶ M') :
    (constantSheaf (smallEtaleSiteTopology (pullback (jCompl i) f)) Ab.{1}).map g ≫
        (kap i f M').inv =
      (kap i f M).inv ≫ (restr (pullback.fst (jCompl i) f)).map
        ((constantSheaf (smallEtaleSiteTopology (openCompl i).toScheme) Ab.{1}).map g) := by sorry
