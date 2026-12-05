-- Prove2me | Theorems.hex_4e.hex_1a.Thm_WeilConjectures_Etale_ordAt_idChart
-- name    : WeilConjectures.Etale.ordAt_idChart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:20.452907+00:00
-- url     : https://prove2.me/theorems/4e1a8efc-2b97-52ee-8122-0b81975ab1a8
-- title:
--   The order of a function at a rational point of a smooth curve is the valuation of the corresponding place
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ separably closed. Let $x$ be a $k$-point of $X$ (a section of $c$) lying in a nonempty affine open $U$. For every place $v$ of $K(X)/k$ whose valuation ring is the image of the local ring $\mathcal O_{X,x}$ in $K(X)$, and every $f\in K(X)$, the order of $f$ at the point of the identity chart of $U$ lifting $x$ equals $v(f)$.
-- source:
--   Auxiliary lemma of this formalization (comparison of two normalisations of the order of a function), no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_d0.Def_WeilConjectures_Etale_CurveGlobal

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct IsDedekindDomain
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
variable [IsSepClosed k]

theorem WeilConjectures.Etale.ordAt_idChart (x : (etalePt (kPts c)).obj (termObj X)) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ U) :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ (v : AlgebraicCurve.Place k X.functionField),
      (algebraMap (X.presheaf.stalk (x.1 (default : Spec (CommRingCat.of k)))) X.functionField).range =
        v.toValuationSubring.toSubring →
      ∀ f : X.functionField,
        (idChart c hU).ordAt (curveLiftPt c x hU hx).1 (algebraMap X.functionField (idChart c hU).L f) =
          v.ord f := by sorry
