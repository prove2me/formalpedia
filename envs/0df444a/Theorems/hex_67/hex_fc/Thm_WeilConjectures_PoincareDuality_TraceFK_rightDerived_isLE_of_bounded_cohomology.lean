-- Prove2me | Theorems.hex_67.hex_fc.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerived_isLE_of_bounded_cohomology
-- name    : WeilConjectures.PoincareDuality.TraceFK.rightDerived_isLE_of_bounded_cohomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:27.512345+00:00
-- url     : https://prove2.me/theorems/67fc1173-45c7-5d1d-893e-504c6e8deca0
-- title:
--   Amplitude of derived functors on bounded complexes
-- statement:
--   Here $P$ is a class of objects stable under isomorphism with $R F(X[-i])$ concentrated in degrees $\le i+d$ for $X$ in $P$. For $K$ concentrated in $[a,a+l]$ with cohomology in $P$, $RF(K)$ is concentrated in degrees $\le a+l+d$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian DerivedCategory
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (P : A → Prop) (d : ℤ)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.rightDerived_isLE_of_bounded_cohomology
    (hP : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hsingle : ∀ (i : ℤ) (X : A), P X →
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d)) :
    ∀ (l : ℕ) (K : DerivedCategory.Plus A) (a : ℤ), K.IsGE a → K.IsLE (a + l) →
      (∀ i, a ≤ i → i ≤ a + l → P ((DerivedCategory.Plus.homologyFunctor A i).obj K)) →
      (F.rightDerivedFunctorPlus.obj K).IsLE (a + l + d) := by sorry
