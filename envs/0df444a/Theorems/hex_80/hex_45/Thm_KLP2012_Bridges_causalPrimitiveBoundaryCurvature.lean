-- Prove2me | Theorems.hex_80.hex_45.Thm_KLP2012_Bridges_causalPrimitiveBoundaryCurvature
-- name    : KLP2012.Bridges.causalPrimitiveBoundaryCurvature
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:50.679568+00:00
-- url     : https://prove2.me/theorems/80456ef7-1e2a-5007-b2b4-70490de0f3f9
-- title:
--   Right-hand curvature of a causal scale primitive convolution
-- statement:
--   Differentiate the causal convolution twice on positive reserves. The remaining finite-interval term vanishes as the interval shrinks to zero, leaving the origin kernel times the origin forcing.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.causalPrimitiveBoundaryCurvature (V : ℝ → ℝ)
    (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVcont : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVm : Measurable V)
    (ρ ρ' : ℝ → ℝ) (hρ : ∀ t≥0,HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0)) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x,ρ u*Wbar V (x-u)
    Tendsto (deriv (deriv C)) (𝓝[>] (0:ℝ)) (𝓝 (V 0*ρ 0))  := by sorry
