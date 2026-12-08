-- Prove2me | Theorems.hex_8e.hex_4d.Thm_Noba2018_Periodic_profilePositiveBarrierC1
-- name    : Noba2018.Periodic.profilePositiveBarrierC1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:39:34.443415+00:00
-- url     : https://prove2.me/theorems/8e4d0d84-1a57-5d93-9889-ac84b2301b7c
-- title:
--   profile Positive Barrier C 1
-- statement:
--   profile Positive Barrier C 1 for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_08.hex_0b.Thm_Noba2018_Periodic_Bridges_profileJetAway
import Theorems.hex_86.hex_22.Thm_Noba2018_Periodic_profileAtPositiveBarrierSlope

open Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.profilePositiveBarrierC1 (W V : ℝ → ℝ) (r C b : ℝ) (hb : 0 < b)
    (hW₀ : ContinuousOn W (Ici 0)) (hWm : MonotoneOn W (Ici 0))
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F (x : ℝ) := r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/C-r*Wdouble V (x-b)
    ContinuousOn F (Ici 0) ∧ ContDiffOn ℝ 1 F (Ioi 0) := by sorry
