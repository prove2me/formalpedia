-- Prove2me | Theorems.hex_82.hex_03.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_eqToIso_pushforward
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_eqToIso_pushforward
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:28.335572+00:00
-- url     : https://prove2.me/theorems/8203c889-97ef-5511-bc2e-5b91e3d68b37
-- title:
--   The derived transport along an equality of morphisms
-- statement:
--   For $u=v:X\to S$, the isomorphism $Ru_*\cong Rv_*$ induced by the transport $u_*=v_*$ is the transport along $u=v$.
-- source:
--   Immediate; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedOfNatIso_eqToIso_pushforward {X S : Scheme.{0}} {u v : X ⟶ S} (h : u = v) :
    (rightDerivedOfNatIso (eqToIso (congrArg smallEtalePushforward h))).hom =
      eqToHom (congrArg (fun m ↦ derivedPush m) h) := by sorry
