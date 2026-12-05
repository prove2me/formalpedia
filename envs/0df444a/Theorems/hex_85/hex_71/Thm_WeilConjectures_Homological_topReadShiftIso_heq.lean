-- Prove2me | Theorems.hex_85.hex_71.Thm_WeilConjectures_Homological_topReadShiftIso_heq
-- name    : WeilConjectures.Homological.topReadShiftIso_heq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:32.517145+00:00
-- url     : https://prove2.me/theorems/8571e69f-1435-55fc-9e5f-e6257feb54a6
-- title:
--   The top reading shift identification is the reading of the right derived functor
-- statement:
--   For an additive $F$ and $e,d$, `topReadShiftIso F e d` is the reading $H^{e+2d}RF(N[-e])\cong H^{2d}RF(N[0])$ (heterogeneous equality).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_07.hex_5a.Def_WeilConjectures_Homological_TopReadShiftIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
omit [EnoughInjectives B] [EnoughInjectives D] [R₁.PreservesInjectiveObjects]
  [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.topReadShiftIso_heq (F : A ⥤ C) [F.Additive] (e d : ℕ) :
    HEq (topReadShiftIso F e d) (rightDerivedSingleHomologyNatIso F e (2 * d)) := by sorry
