-- Prove2me | Theorems.hex_ad.hex_5e.Thm_Noba2018_Periodic_Bridges_profileFirstAll
-- name    : Noba2018.Periodic.Bridges.profileFirstAll
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:32:08.941407+00:00
-- url     : https://prove2.me/theorems/ad5e9d3d-9d3e-5106-a850-bfc8c8d405c3
-- title:
--   Exact first derivative of the positive-barrier profile at every positive reserve
-- statement:
--   Glue the matching first derivative across the barrier using actual convolution continuity and the primitive derivative.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_f8.hex_eb.Thm_Noba2018_Periodic_Bridges_modelConvolutionDeriv
import Theorems.hex_4c.hex_6f.Thm_Noba2018_Periodic_Bridges_derivAcrossPositiveBarrier
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.profileFirstAll (W V : ℝ → ℝ) (r d b : ℝ) (hb : 0 < b)
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
    let D := fun x => r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b)
    ∀ x > 0, HasDerivAt F (D x) x := by sorry
