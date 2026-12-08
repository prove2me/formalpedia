-- Prove2me | Theorems.hex_4c.hex_6f.Thm_Noba2018_Periodic_Bridges_derivAcrossPositiveBarrier
-- name    : Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:39:54.43426+00:00
-- url     : https://prove2.me/theorems/4c6f8de0-8f2f-5f66-9bee-8ef223bf7703
-- title:
--   Join a derivative across the positive barrier
-- statement:
--   A continuous extension of the derivative on both sides gives the derivative at the joining point.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.FDeriv.Extend
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier (b : ℝ) (hb : 0 < b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (h : ∀ x > 0, x ≠ b → HasDerivAt f (g x) x) :
    ∀ x > 0, HasDerivAt f (g x) x := by sorry
