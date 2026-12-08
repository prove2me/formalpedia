-- Prove2me | Theorems.hex_64.hex_07.Thm_Noba2018_Periodic_Bridges_classicalAffineCandidateC2
-- name    : Noba2018.Periodic.Bridges.classicalAffineCandidateC2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:46:39.915155+00:00
-- url     : https://prove2.me/theorems/640728d2-8682-5731-98fc-98c78fcf6aeb
-- title:
--   Smooth gluing of a scale and its affine continuation
-- statement:
--   Match the function and first two derivative jets at the positive classical barrier.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_4c.hex_6f.Thm_Noba2018_Periodic_Bridges_derivAcrossPositiveBarrier
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalAffineCandidateC2 (b k : ℝ) (hb : 0 < b) (W : ℝ → ℝ)
    (hW : ContinuousOn W (Ioi 0))
    (hD : ContinuousOn (deriv W) (Ioi 0))
    (hE : ContinuousOn (deriv (deriv W)) (Ioi 0))
    (hW1 : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hW2 : ∀ x > 0, HasDerivAt (deriv W) (deriv (deriv W) x) x)
    (hfit : k*deriv W b = 1) (hstationary : deriv (deriv W) b = 0) :
    ContDiffOn ℝ 2 (fun x : ℝ => if x ≤ b then k*W x else x-b+k*W b) (Ioi 0) := by sorry
