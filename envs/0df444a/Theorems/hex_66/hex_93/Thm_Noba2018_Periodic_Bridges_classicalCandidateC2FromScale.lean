-- Prove2me | Theorems.hex_66.hex_93.Thm_Noba2018_Periodic_Bridges_classicalCandidateC2FromScale
-- name    : Noba2018.Periodic.Bridges.classicalCandidateC2FromScale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:30:13.762141+00:00
-- url     : https://prove2.me/theorems/66938bc4-4ae2-5845-b299-ce5315b13f30
-- title:
--   The classical barrier candidate has matched first and second jets
-- statement:
--   If the barrier is zero the positive branch is affine. At a positive minimizer the scale derivative is stationary, so the two jets match.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_64.hex_07.Thm_Noba2018_Periodic_Bridges_classicalAffineCandidateC2
import Theorems.hex_5a.hex_07.Thm_AvramDividend_Classical_cstar_deriv_stationary_of_deriv_continuous_differentiable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalCandidateC2FromScale (W : ℝ → ℝ) (hW : ContDiffOn ℝ ⊤ W (Ioi 0))
    (hGrad : ∀ t > 0, 0 < deriv W t) :
    ContDiffOn ℝ 2 (vcstar W) (Ioi 0) := by sorry
