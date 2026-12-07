-- Prove2me | Theorems.hex_67.hex_ae.Thm_WeilConjectures_Etale_H1muEquivPic_pullbackH
-- name    : WeilConjectures.Etale.H1muEquivPic_pullbackH
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:55:07.967278+00:00
-- url     : https://prove2.me/theorems/67aee915-b30f-5668-9d24-029314da8d61
-- title:
--   For a semilinear isomorphism of smooth proper curves over algebraically closed fields, the identification of $H^1(\mathbb Z/n)$ with $n$-torsion divisor classes is compatible with pullback
-- statement:
--   Let $Y$ and $Y'$ be integral schemes, $\theta\colon Y'\to Y$ an isomorphism, $K$ and $K'$ algebraically closed fields, $c\colon Y\to\operatorname{Spec}K$ and $c'\colon Y'\to\operatorname{Spec}K'$ proper morphisms, smooth of relative dimension $1$, and $\rho\colon K\cong K'$ a ring isomorphism such that $c\circ\theta$ equals $c'$ followed by the morphism $\operatorname{Spec}K'\to\operatorname{Spec}K$ induced by $\rho$ ($h_{\theta c}$). Let $n$ be a nonzero natural number whose images in $K$ and in $K'$ are nonzero ($h_n$, $h_n'$), $\zeta\in K$ and $\zeta'\in K'$ primitive $n$-th roots of unity with $\rho(\zeta)=\zeta'$, and $x$ an element of $H^1$ of the constant sheaf $\mathbb Z/n$ on $Y$ (`Etale.constZN Y n`). Regard the function fields as extensions of $K$ and $K'$ (`Etale.ffAlg`), and write $\phi_\zeta$ for the map `Etale.phi` from the constant sheaf $\mathbb Z/n$ to $\mu_n$ attached to $\zeta$.
--
--   Then the divisor class in `AlgebraicCurve.Pic` of the function field of $Y'$ underlying `Etale.H1muEquivPic c' n hn'` of the image under $\phi_{\zeta'}$ of the pullback `Etale.pullbackH θ (Etale.ZN n) 1 x` equals the transport `Curve.picTransport ρ (Etale.psiFF θ) _` of the class underlying `Etale.H1muEquivPic c n hn` of the image of $x$ under $\phi_\zeta$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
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
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
  {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
  [IsAlgClosed K] [IsAlgClosed K'] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 c']
  [IsProper c] [IsProper c'] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) (hn' : (n : K') ≠ 0)
include hθc

theorem WeilConjectures.Etale.H1muEquivPic_pullbackH {ζ : K} {ζ' : K'} (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n)
    (hρ : ρ ζ = ζ') (x : (WeilConjectures.Etale.constZN Y n).H 1) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    (WeilConjectures.Etale.H1muEquivPic c' n hn' (Sheaf.H.map (WeilConjectures.Etale.phi c' n hζ') 1 (WeilConjectures.Etale.pullbackH θ (WeilConjectures.Etale.ZN n) 1 x)) :
        AlgebraicCurve.Pic K' Y'.functionField) =
      WeilConjectures.Curve.picTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc)
        (WeilConjectures.Etale.H1muEquivPic c n hn (Sheaf.H.map (WeilConjectures.Etale.phi c n hζ) 1 x)) := by sorry
