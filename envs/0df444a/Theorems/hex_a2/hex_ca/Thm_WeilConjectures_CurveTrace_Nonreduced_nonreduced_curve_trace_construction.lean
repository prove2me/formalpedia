-- Prove2me | Theorems.hex_a2.hex_ca.Thm_WeilConjectures_CurveTrace_Nonreduced_nonreduced_curve_trace_construction
-- name    : WeilConjectures.CurveTrace.Nonreduced.nonreduced_curve_trace_construction
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:50:56.146604+00:00
-- url     : https://prove2.me/theorems/a2ca931d-f3ce-5906-8b13-7339f5cc6cca
-- title:
--   A trace construction exists for every dense compactification of a curve
-- statement:
--   Let $k$ be algebraically closed, $f:X\to\operatorname{Spec}k$ flat, of finite presentation, quasi-compact, separated and of relative dimension $1$, $f=p\circ j$ with $j$ an open immersion of dense image and $p$ proper, and $n\ge1$ invertible in $k$. Then a trace construction `Construction j p n hn` exists.
--   A `Construction j p n hn` packages the data defining the trace $\operatorname{Tr}_X:H^2_c(X,\mu_n)\to\mathbb Z/n$ of a curve $X$ over an algebraically closed field $k$ (compactified by $(j,p)$): the identification of $H^2_c$ with $(\mathbb Z/n)^{c}$ over the irreducible components, and the multiplicities.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem WeilConjectures.CurveTrace.Nonreduced.nonreduced_curve_trace_construction
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {X P : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [hFlat : Flat f] [hFP : LocallyOfFinitePresentation f] [hQC : QuasiCompact f]
    [hSep : IsSeparated f] (hCurve : f.HasRelativeDimension 1)
    (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [hProper : IsProper p]
    (hFactor : j ≫ p = f) (hDense : DenseRange j)
    (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0) :
    Nonempty (Construction j p n hn) := by sorry
