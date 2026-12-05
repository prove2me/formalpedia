-- Prove2me | Theorems.hex_b4.hex_96.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_rightDerived_topEdge
-- name    : WeilConjectures.PoincareDuality.TraceFK.isIso_rightDerived_topEdge
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:26.08749+00:00
-- url     : https://prove2.me/theorems/b496eda2-44de-5385-9256-c1ac620d8c1c
-- title:
--   The top edge of a derived functor
-- statement:
--   Here $P$ is a class of objects stable under isomorphism with $R F(X[-i])$ concentrated in degrees $\le i+d$ for $X$ in $P$. If the cohomology of $\tau_{\le e-1}K$ lies in $P$, the map $H^{e+d}(RF(K))\to H^{e+d}(RF(H^e(K)[-e]))$ is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian DerivedCategory
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (P : A → Prop) (d : ℤ)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.isIso_rightDerived_topEdge
    (hP : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hsingle : ∀ (i : ℤ) (X : A), P X →
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d))
    (K : DerivedCategory.Plus A) (e : ℤ)
    (hK : ∀ i, P ((DerivedCategory.Plus.homologyFunctor A i).obj
      (((DerivedCategory.Plus.TStructure.t (C := A)).truncLE (e - 1)).obj K))) :
    IsIso ((DerivedCategory.Plus.homologyFunctor B (e + d)).map
      (F.rightDerivedFunctorPlus.map (((DerivedCategory.Plus.TStructure.t (C := A)).truncGEπ e).app K))) := by sorry
