-- Prove2me | Theorems.hex_67.hex_eb.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_eq_kummerDegree_of_smooth
-- name    : WeilConjectures.CurveTrace.Nonreduced.trace_eq_kummerDegree_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:57.706536+00:00
-- url     : https://prove2.me/theorems/67ebc9ec-ed84-5374-b1fa-fe8283d28094
-- title:
--   For a smooth integral compactification, the curve trace is the Kummer degree
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion of dense image, $p:P\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$ with $P$ integral, $n\ge1$ invertible, and $D$ a trace construction. For $z\in H^2_c(X,\mu_n)$, $\operatorname{Tr}_D(z)$ equals the degree (`H2muEquivZMod p`, $H^2(P,\mu_n)\cong\mathbb Z/n$) of `forgetSupport j n z`.
--   A `Construction j p n hn` packages the data defining the trace $\operatorname{Tr}_X:H^2_c(X,\mu_n)\to\mathbb Z/n$ of a curve $X$ over an algebraically closed field $k$ (compactified by $(j,p)$): the identification of $H^2_c$ with $(\mathbb Z/n)^{c}$ over the irreducible components, and the multiplicities.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.1–1.1.3.3, p. 306; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.trace_eq_kummerDegree_of_smooth {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    [IsProper p] [SmoothOfRelativeDimension 1 p] [IsIntegral P] (hdense : DenseRange j)
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction j n)]
    (D : Construction j p n hn) (z : HcTwo j n) :
    trace D z = WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod p n hn (forgetSupport j n z) := by sorry
