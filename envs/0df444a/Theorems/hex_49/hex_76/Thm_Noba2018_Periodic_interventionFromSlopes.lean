-- Prove2me | Theorems.hex_49.hex_76.Thm_Noba2018_Periodic_interventionFromSlopes
-- name    : Noba2018.Periodic.interventionFromSlopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:46:29.593484+00:00
-- url     : https://prove2.me/theorems/49769412-84dc-56ff-9401-b0c7d49eae01
-- title:
--   The optimal one-step dividend is the surplus above the barrier
-- statement:
--   Use monotonicity of the adjusted value below the barrier and antitonicity above it to maximize over all feasible dividends.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.interventionFromSlopes (f : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ f t)
    (hl : ∀ t, 0 < t → t < b → 1 ≤ deriv f t)
    (hr : ∀ t > b, deriv f t ≤ 1) :
    ∀ x ≥ 0, Noba2018.Periodic.intervention f x =
      if x ≤ b then 0 else x-b+f b-f x := by sorry
