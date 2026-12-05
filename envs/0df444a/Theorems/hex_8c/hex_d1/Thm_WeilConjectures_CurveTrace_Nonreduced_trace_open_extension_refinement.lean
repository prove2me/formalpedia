-- Prove2me | Theorems.hex_8c.hex_d1.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_open_extension_refinement
-- name    : WeilConjectures.CurveTrace.Nonreduced.trace_open_extension_refinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:59.740678+00:00
-- url     : https://prove2.me/theorems/8cd12810-0266-5673-91d8-5514939d8ecf
-- title:
--   Trace of a class supported in a component open, read on a smooth refinement
-- statement:
--   Let $k$ be algebraically closed, $j:X\to Q$ open, $q:Q\to\operatorname{Spec}k$, $D$ a trace construction, $i$ a component, $U\subset i$ a nonempty open with irreducible reduction, and $\bar U$ a proper smooth integral curve $c:\bar U\to\operatorname{Spec}k$ with a finite $r:\bar U\to Q_{\mathrm{red}}$ refining $U_{\mathrm{red}}$ (cartesian square with an open immersion $j_{\bar U}$). For $w\in H^2_c(U,\mu_n)$, $\operatorname{Tr}_D$ of the image of $w$ in $H^2_c(X,\mu_n)$ equals $e_i\cdot\deg_c\big((Q_{\mathrm{red}}\to Q)\,r)^*\,\texttt{forgetSupport}(w)\big)$, $e_i$ the generic multiplicity of $i$.
--   `q2OpenSheafMap u j n` is the inclusion $(ju)_!\mu_n\to j_!\mu_n$ of compactly supported Kummer coefficients along an open immersion $u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.3 and Lemma 1.1.4, pp. 306–307. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.trace_open_extension_refinement {k : Type} [Field k] [IsAlgClosed k] {X Q Ub : Scheme.{0}}
    (j : X ⟶ Q) [IsOpenImmersion j] (q : Q ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (D : Construction j q n hn) (i : irreducibleComponents X) (U : X.Opens) (hU : (U : Set X).Nonempty)
    (hSub : (U : Set X) ⊆ (i : Set X)) [IrreducibleSpace (reducedOpen (U.ι ≫ j))]
    (jUb : reducedOpen (U.ι ≫ j) ⟶ Ub) [IsOpenImmersion jUb] {r : Ub ⟶ reduction Q} [IsFinite r]
    (hr : IsPullback (𝟙 _) jUb (reducedOpenMap (U.ι ≫ j)) r)
    (c : Ub ⟶ Spec (.of k)) (hc : r ≫ reductionInclusion Q ≫ q = c) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [IsIntegral Ub]
    [IsIso (muRestriction U.ι n)] [IsIso (muRestriction (U.ι ≫ j) n)] (w : HcTwo (U.ι ≫ j) n) :
    trace D (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w) =
      (genericMultiplicity X i : ZMod n) * WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod c n hn
        (pullbackCoeff (r ≫ reductionInclusion Q) (betaMu (r ≫ reductionInclusion Q) n) 2
          (forgetSupport (U.ι ≫ j) n w)) := by sorry
