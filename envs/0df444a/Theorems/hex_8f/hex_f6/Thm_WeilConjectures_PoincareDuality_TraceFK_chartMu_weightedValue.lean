-- Prove2me | Theorems.hex_8f.hex_f6.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMu_weightedValue
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartMu_weightedValue
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:53.861727+00:00
-- url     : https://prove2.me/theorems/8ff6c983-9aa8-5346-85c2-2c1bc82e061b
-- title:
--   The weighted stalk trace on μ_n
-- statement:
--   For a geometric point $s$ of $Y$ with values in an algebraically closed field, `fibreWeight f s t` is the length of the local ring of the fibre at the point $t$ above $s$. The weighted trace on the stalk of $f_*f^*\mu_n$ at $s$ is, in values, the product of the values at the points above $s$ raised to their weights.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_4e.hex_cc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartMu_weightedValue {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (n : ℕ)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward f).obj ((smallEtalePullback f).obj (mu Y n))))) :
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    chartUnitValue (chartMuPointEval s n (weightedStalkTrace f s (mu Y n) (fibreWeight f s) z)) =
      ∏ t : FibPt f s, chartUnitValue (chartMuPointEval t.val n
        (stalkMap f s (mu X n) t ((Scheme.pointSmallEtale s).sheafFiber.map
          ((smallEtalePushforward f).map (flat f (betaMu f n))) z))) ^ fibreWeight f s t := by sorry
