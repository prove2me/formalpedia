-- Prove2me | Theorems.hex_b4.hex_11.Thm_WeilConjectures_Homological_postExactComparison_shift
-- name    : WeilConjectures.Homological.postExactComparison_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:09.368048+00:00
-- url     : https://prove2.me/theorems/b41123f3-3007-5970-a556-34b8b2b70ef9
-- title:
--   The post-exact comparison commutes with the shift steps
-- statement:
--   For additive $P$, exact $L$ and $K\in D^+$, the comparison $R(LP)\cong L^+RP$ is compatible with the shift steps of $R(LP)$ and of $L^+\circ RP$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_65.Def_WeilConjectures_Homological_PostExactUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

theorem WeilConjectures.Homological.postExactComparison_shift (K : DerivedCategory.Plus A) :
    (postExactComparison P L).app (K⟦(1 : ℤ)⟧) ≫ (pullPlus L).map ((rfShift P).app K) ≫
        ((pullPlus L).commShiftIso (1 : ℤ)).hom.app (P.rightDerivedFunctorPlus.obj K) =
      (rfShift (P ⋙ L)).app K ≫ ((postExactComparison P L).app K)⟦(1 : ℤ)⟧' := by sorry
