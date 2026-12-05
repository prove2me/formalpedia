-- Prove2me | Theorems.hex_6a.hex_dd.Thm_WeilConjectures_CurveTrace_Nonreduced_trace_transfer_component_refinement
-- name    : WeilConjectures.CurveTrace.Nonreduced.trace_transfer_component_refinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:26.159162+00:00
-- url     : https://prove2.me/theorems/6addb3ae-b166-52a4-9d4e-c79a5e493f9b
-- title:
--   Transfer read on a component open through a smooth refinement
-- statement:
--   Let $k$ be algebraically closed, $Y$ a smooth irreducible curve densely in a proper smooth $P$ ($p_Y$ of relative dimension $1$), $u:U\to Y$ flat, quasi-finite, of finite presentation with $U$ irreducible of generic multiplicity $d$ and smooth irreducible reduction, $(j_U,p)$ an open-in-finite model of $j_Yu$, $r:\bar U\to Q_{\mathrm{red}}$ a finite dominant refinement with $\bar U$ proper smooth integral over $k$ (and $r$ composed with $p$ flat of finite presentation), $n$ invertible and $D_Y$ a trace construction. For $z$, $\operatorname{Tr}_{D_Y}(\operatorname{Tr}_uz)=d\cdot\deg_c\big(((Q_{\mathrm{red}}\to Q)\,r)^*\,\texttt{forgetSupport}(\kappa z)\big)$.
--   `compactTransfer j p F` is the transfer $H^2(Q,j_!(pj)^*F)\to H^2(P,F)$ induced in degree $2$ by the supported trace of the open-in-finite model $(j,p)$ (SGA 4, Exp. XVII, 6.2.3).
--   `transferCoeff u jY j p h n` is the coefficient map $(pj)^*j_{Y!}\mu_{Y,n}\to\mu_{X,n}$ of the transfer, for $pj=j_Yu$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.4–1.1.5, pp. 307–309. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

theorem WeilConjectures.CurveTrace.Nonreduced.trace_transfer_component_refinement {k : Type} [Field k] [IsAlgClosed k] {U Y Q P Ub : Scheme.{0}}
    (u : U ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k)) [IsProper pY] [SmoothOfRelativeDimension 1 pY]
    (hYdense : DenseRange jY) [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (jU : U ⟶ Q) [IsOpenImmersion jU] (p : Q ⟶ P) [IsFinite p] (h : jU ≫ p = u ≫ jY)
    [Flat (jU ≫ p)] [LocallyOfFinitePresentation (jU ≫ p)] [IrreducibleSpace U]
    (d : ℕ) (hd : ∀ i, genericMultiplicity U i = d)
    [SmoothOfRelativeDimension 1 (reducedOpenMap jU ≫ reductionInclusion Q ≫ p ≫ pY)]
    [Flat (reducedOpenMap jU ≫ reductionInclusion Q ≫ p)]
    [LocallyOfFinitePresentation (reducedOpenMap jU ≫ reductionInclusion Q ≫ p)]
    [IrreducibleSpace (reducedOpen jU)]
    (jUb : reducedOpen jU ⟶ Ub) [IsOpenImmersion jUb] {r : Ub ⟶ reduction Q} [IsFinite r]
    (hr : IsPullback (𝟙 _) jUb (reducedOpenMap jU) r)
    [Flat (r ≫ reductionInclusion Q ≫ p)] [LocallyOfFinitePresentation (r ≫ reductionInclusion Q ≫ p)]
    [IsDominant (r ≫ reductionInclusion Q ≫ p)]
    (c : Ub ⟶ Spec (.of k)) (hc : (r ≫ reductionInclusion Q ≫ p) ≫ pY = c) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [IsIntegral Ub]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction jU n)] (DY : Construction jY pY n hn)
    (z : (compactH jU 2).obj ((smallEtalePullback (jU ≫ p)).obj ((shriek jY).obj (mu Y n)))) :
    trace DY (compactTransfer jU p ((shriek jY).obj (mu Y n)) z) =
      d • WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod c n hn
        (pullbackCoeff (r ≫ reductionInclusion Q) (betaMu (r ≫ reductionInclusion Q) n) 2
          (forgetSupport jU n ((compactH jU 2).map (transferCoeff u jY jU p h n) z))) := by sorry
