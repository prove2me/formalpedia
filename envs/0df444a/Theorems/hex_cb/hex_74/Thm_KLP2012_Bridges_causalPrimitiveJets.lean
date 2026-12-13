-- Prove2me | Theorems.hex_cb.hex_74.Thm_KLP2012_Bridges_causalPrimitiveJets
-- name    : KLP2012.Bridges.causalPrimitiveJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:00:05.860334+00:00
-- url     : https://prove2.me/theorems/cb7425b8-5948-5131-9afe-1866273f5ea6
-- title:
--   Local jets of a causal primitive with smooth forcing
-- statement:
--   The first derivative differentiates the primitive kernel. For the second, reverse the convolution and differentiate the smooth forcing, including its endpoint contribution.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.causalPrimitiveJets (V : ℝ → ℝ)
    (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVcont : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVm : Measurable V)
    (ρ ρ' : ℝ → ℝ) (hρ : ∀ t≥0,HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0)) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x,ρ u*Wbar V (x-u)
    ∀ s > 0,
      DifferentiableAt ℝ C s ∧ DifferentiableAt ℝ (deriv C) s  := by sorry
