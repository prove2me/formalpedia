-- Prove2me | Theorems.hex_bf.hex_ac.Thm_WeilConjectures_Etale_divisorEquiv_secT
-- name    : WeilConjectures.Etale.divisorEquiv_secT
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:59:58.908133+00:00
-- url     : https://prove2.me/theorems/bfac9455-df1c-5924-9abd-01d8aa887a9c
-- title:
--   Under the hypotheses stated below, transport of global sections of the divisor sheaf along a semilinear isomorphism of smooth proper curves corresponds to transport of divisors of the function fields
-- statement:
--   Let $Y$ and $Y'$ be integral schemes with compact underlying spaces, $\theta\colon Y'\to Y$ an isomorphism, $K$ and $K'$ fields that are separably closed and algebraically closed, $c\colon Y\to\operatorname{Spec}K$ and $c'\colon Y'\to\operatorname{Spec}K'$ proper morphisms, smooth of relative dimension $1$, and $\rho\colon K\cong K'$ a ring isomorphism such that $c\circ\theta$ equals $c'$ followed by the morphism $\operatorname{Spec}K'\to\operatorname{Spec}K$ induced by $\rho$. Let $x$ be a global section of the sheaf `Etale.Dq c` on the small étale site of $Y$.
--
--   Then, with the function fields regarded as extensions of $K$ and $K'$ (`Etale.ffAlg`), `divisorEquiv c'` of the transported section `secT θ c c' ρ hθc x` equals the transport of divisors `Curve.divTransport`, attached to $\rho$ and to the isomorphism of function fields `psiFF θ`, of `divisorEquiv c x`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']
variable [IsAlgClosed K] [IsAlgClosed K'] [IsProper c] [IsProper c'] [CompactSpace Y]
  [CompactSpace Y']

theorem WeilConjectures.Etale.divisorEquiv_secT (x : ToType ((WeilConjectures.Etale.Dq c).obj.obj (op (WeilConjectures.Etale.termObj Y)))) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    WeilConjectures.Etale.divisorEquiv c' (WeilConjectures.Etale.secT θ c c' ρ hθc x) =
      WeilConjectures.Curve.divTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc) (WeilConjectures.Etale.divisorEquiv c x) := by sorry
