-- Prove2me | Theorems.hex_ca.hex_80.Thm_WeilConjectures_Homological_rightDerivedSingleHomologyNatIso_zero_heq
-- name    : WeilConjectures.Homological.rightDerivedSingleHomologyNatIso_zero_heq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:14.633521+00:00
-- url     : https://prove2.me/theorems/ca80f247-5520-50ba-9b5b-20a560f018cf
-- title:
--   The reading of a right derived functor in degree zero is the identity
-- statement:
--   For an additive $P$ and $q$, the reading in degrees $(0,q)$ is the identity of $H^qRP(N[0])$ (heterogeneous equality).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)
variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (P : A ⥤ C) [P.Additive]

theorem WeilConjectures.Homological.rightDerivedSingleHomologyNatIso_zero_heq (q : ℕ) :
    HEq (rightDerivedSingleHomologyNatIso P 0 q)
      (Iso.refl (DerivedCategory.Plus.singleFunctor A 0 ⋙ P.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C (q : ℤ))) := by sorry
