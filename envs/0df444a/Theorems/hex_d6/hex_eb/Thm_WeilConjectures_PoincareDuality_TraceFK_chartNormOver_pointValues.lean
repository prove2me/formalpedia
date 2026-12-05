-- Prove2me | Theorems.hex_d6.hex_eb.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormOver_pointValues
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormOver_pointValues
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:22.381047+00:00
-- url     : https://prove2.me/theorems/d6eba0a3-0f8c-5893-a232-8b121d672967
-- title:
--   The norm over an étale object at a point
-- statement:
--   Here $f:X\to Y$ is finite and flat over a locally noetherian $Y$, and the norm of $f$ sends functions on $f^{-1}(V)$ to functions on $V$. For a geometric point $s$ of $Y$ with values in an algebraically closed field, `fibreWeight f s t` is the length of the local ring of the fibre at the point $t$ above $s$. For $V$ affine étale over $Y$ and a point $x$ of $V$ above $s$, the norm of $a$ at $x$ is $\prod_t a(t)^{\text{fibreWeight}(t)}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_16.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAffine
import Definitions.hex_cf.hex_29.Def_WeilConjectures_PoincareDuality_TraceFKChartNormPointEval

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormOver_pointValues {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [IsLocallyNoetherian Y] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (V : Y.Etale) [IsAffine V.left]
    (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : Γ(((smallEtaleBaseChange f).obj V).left, ⊤)) :
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    chartPointRingEval x.left (chartNormOver f V a) =
      ∏ t : FibPt f s, chartPointRingEval (liftPt f s t x).left a ^ fibreWeight f s t := by sorry
