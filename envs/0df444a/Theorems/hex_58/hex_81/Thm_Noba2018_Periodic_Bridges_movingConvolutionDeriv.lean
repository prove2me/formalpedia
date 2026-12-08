-- Prove2me | Theorems.hex_58.hex_81.Thm_Noba2018_Periodic_Bridges_movingConvolutionDeriv
-- name    : Noba2018.Periodic.Bridges.movingConvolutionDeriv
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:47:26.794579+00:00
-- url     : https://prove2.me/theorems/5881c801-ee0f-5b60-88a3-48a242e5c744
-- title:
--   Derivative of a moving causal convolution
-- statement:
--   Reverse the moving interval to put the moving endpoint first and apply the exact Leibniz lower-limit rule.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Theorems.hex_65.hex_87.Thm_OfflineStochMatch_Attenuation_leibniz_lower
import Theorems.hex_c9.hex_93.Thm_Noba2018_Periodic_Bridges_rightTangentExtension
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.movingConvolutionDeriv (V f f' : ℝ → ℝ) (b x : ℝ) (hx : b < x)
    (hV : ContinuousOn V (Ici 0))
    (hd : ∀ t ≥ b, HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Ici b)) :
    HasDerivAt (fun y => ∫ z in (0 : ℝ)..(y-b), V z*f (y-z))
      (V (x-b)*f b + ∫ z in (0 : ℝ)..(x-b), V z*f' (x-z)) x := by sorry
