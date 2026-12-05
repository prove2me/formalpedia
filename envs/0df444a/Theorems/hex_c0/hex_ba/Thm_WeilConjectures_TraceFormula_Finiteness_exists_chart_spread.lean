-- Prove2me | Theorems.hex_c0.hex_ba.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_spread
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_chart_spread
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:38:28.247434+00:00
-- url     : https://prove2.me/theorems/c0ba0eb9-8b0e-5c6b-ae03-fb53b9d8a30f
-- title:
--   Spreading out a finite separable extension of the function field over an étale chart
-- statement:
--   Let $X$ be integral and smooth of relative dimension 1 over a field, $U$ a nonempty affine open, $B$ a domain étale over $\Gamma(X,U)$ and `chart hU φ hφ` the corresponding étale $X$-scheme. For every field $M$ finite and separable over $k(X)\otimes_{\Gamma(X,U)}B$ and finite over $k(X)$, there are an étale $V'\to$ the chart and an isomorphism of its generic fibre with $\operatorname{Spec}M$, compatible with the structure maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField
set_option maxHeartbeats 1600000
include c

theorem WeilConjectures.TraceFormula.Finiteness.exists_chart_spread {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] {B : CommRingCat.{0}}
    (φ : Γ(X, U) ⟶ B) (hφ : φ.hom.Etale) [IsDomain B] :
    letI := φ.hom.toAlgebra
    haveI : Algebra.Etale Γ(X, U) B := hφ
    haveI := functionField_isFractionRing_of_isAffineOpen X U hU
    ∀ (M : Type) [Field M] [Algebra (X.functionField ⊗[Γ(X, U)] B) M] [Algebra X.functionField M]
      [IsScalarTower X.functionField (X.functionField ⊗[Γ(X, U)] B) M]
      [FiniteDimensional (X.functionField ⊗[Γ(X, U)] B) M] [FiniteDimensional X.functionField M]
      [Algebra.IsSeparable (X.functionField ⊗[Γ(X, U)] B) M]
      [Algebra.IsSeparable X.functionField M],
      ∃ (V' : X.Etale) (f : V' ⟶ chart hU φ hφ)
        (ι : (smallEtaleBaseChange (genericMap X)).obj V' ≅ etaleObj X.functionField M),
        ι.inv ≫ (smallEtaleBaseChange (genericMap X)).map f ≫ (chartFibreObjIso hU φ hφ).hom =
          etaleHom X.functionField (X.functionField ⊗[Γ(X, U)] B) M := by sorry
