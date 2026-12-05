-- Prove2me | Theorems.hex_aa.hex_82.Thm_WeilConjectures_TraceFormula_Finiteness_exists_spread_pt
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_spread_pt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:48:59.155062+00:00
-- url     : https://prove2.me/theorems/aa823943-5104-5e21-a2be-5c38a764af1c
-- title:
--   Étale neighbourhoods of the generic fibre spread out over the curve
-- statement:
--   In the setting of `exists_chart_spread`: for a geometric point $\xi$ of $\operatorname{Spec}k(X)$, an étale $W$ over $\operatorname{Spec}k(X)$ mapping to the generic fibre of the chart, and a point $w$ of $W$ over $\xi$, there are an étale $V'$ over the chart, a map from the generic fibre of $V'$ to $W$ compatible with the maps to the chart, and a point of $V'$ over $\eta\circ\xi$ that maps to $w$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField
set_option maxHeartbeats 1600000
include c

theorem WeilConjectures.TraceFormula.Finiteness.exists_spread_pt {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {B : CommRingCat.{0}} (φ : Γ(X, U) ⟶ B) (hφ : φ.hom.Etale) [IsDomain B]
    {W : (Spec X.functionField).Etale}
    (ψ : W ⟶ (smallEtaleBaseChange (genericMap X)).obj (chart hU φ hφ))
    (w : (Scheme.pointSmallEtale ξ).fiber.obj W) :
    ∃ (V' : X.Etale) (f : V' ⟶ chart hU φ hφ)
      (ρ : (smallEtaleBaseChange (genericMap X)).obj V' ⟶ W)
      (v' : (Scheme.pointSmallEtale (ξ ≫ genericMap X)).fiber.obj V'),
      ρ ≫ ψ = (smallEtaleBaseChange (genericMap X)).map f ∧
      (Scheme.pointSmallEtale ξ).fiber.map ρ
        (liftPt (genericMap X) (ξ ≫ genericMap X) ⟨ξ, rfl⟩ v') = w := by sorry
