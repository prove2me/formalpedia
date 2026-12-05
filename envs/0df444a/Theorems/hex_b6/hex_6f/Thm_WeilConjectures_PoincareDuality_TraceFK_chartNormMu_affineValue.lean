-- Prove2me | Theorems.hex_b6.hex_6f.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormMu_affineValue
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormMu_affineValue
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:33.059547+00:00
-- url     : https://prove2.me/theorems/b66ff5f3-38bb-55e6-b9b3-e0245525a76e
-- title:
--   Values of the norm on μ_n at a point
-- statement:
--   Here $f:X\to Y$ is finite and flat over a locally noetherian $Y$, and the norm of $f$ sends functions on $f^{-1}(V)$ to functions on $V$. For a geometric point $s$ of $Y$ with values in an algebraically closed field, `fibreWeight f s t` is the length of the local ring of the fibre at the point $t$ above $s$. The value at $s$ of the norm of $z\in\mu_n(f^{-1}U)$ is the weighted product of its values at the points above $s$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_6e.hex_b0.Def_WeilConjectures_PoincareDuality_TraceFKChartNormKummer
import Definitions.hex_4e.hex_cc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuWeighted

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormMu_affineValue {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [IsLocallyNoetherian Y] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (n : ℕ) (V : Y.AffineEtale) :
    let U := (Scheme.AffineEtale.Spec Y).obj V
    let U' := (smallEtaleBaseChange f).obj U
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    ∀ (x : (Scheme.pointSmallEtale s).fiber.obj U) (z : ToType ((mu X n).obj.obj (op U'))),
      chartUnitValue (chartMuPointEval s n
        ((Scheme.pointSmallEtale s).toPresheafFiber U x (mu Y n).obj
          ((chartNormMu f n).hom.app (op U) z))) =
      ∏ t : FibPt f s, chartUnitValue (chartMuPointEval t.val n
        (stalkMap f s (mu X n) t ((Scheme.pointSmallEtale s).toPresheafFiber U x
          ((smallEtalePushforward f).obj (mu X n)).obj z))) ^ fibreWeight f s t := by sorry
