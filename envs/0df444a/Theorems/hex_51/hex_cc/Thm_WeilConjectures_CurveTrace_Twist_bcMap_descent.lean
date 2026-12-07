-- Prove2me | Theorems.hex_51.hex_cc.Thm_WeilConjectures_CurveTrace_Twist_bcMap_descent
-- name    : WeilConjectures.CurveTrace.Twist.bcMap_descent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:10:53.449302+00:00
-- url     : https://prove2.me/theorems/51cc0144-9bc8-59bc-9589-b62581a3a022
-- title:
--   The base change map commutes with self-maps over the base
-- statement:
--   Let $g',f'$ over $f,\pi$ be a cartesian square (universe $0$), with self-maps $\sigma$ of $X'$ and $F$ of $Y'$ forming a cartesian square, $\pi\circ\sigma=\pi$ and $g'\circ F=g'$. For $A$ on $Y_{ét}$, $\sigma^{*}$ of the base change map followed by base change for $(F,\sigma)$ and the identification $F^{*}g'^{*}\cong g'^{*}$ equals $\sigma^{*}\pi^{*}\cong\pi^{*}$ followed by the base change map.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh

open WeilConjectures WeilConjectures.CurveTrace
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {π : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (H : IsPullback g' f' f π) (σ : X' ⟶ X') (F : Y' ⟶ Y') (H' : IsPullback F f' f' σ)
  (hσ : σ ≫ π = π) (hF : F ≫ g' = g')

theorem WeilConjectures.CurveTrace.Twist.bcMap_descent (A : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback σ).map ((bcMap H).app A) ≫ (bcMap H').app ((smallEtalePullback g').obj A) ≫
        (smallEtalePushforward f').map ((PullbackCoh.descIso g' F hF).hom.app A) =
      (PullbackCoh.descIso π σ hσ).hom.app ((smallEtalePushforward f).obj A) ≫ (bcMap H).app A := by sorry
