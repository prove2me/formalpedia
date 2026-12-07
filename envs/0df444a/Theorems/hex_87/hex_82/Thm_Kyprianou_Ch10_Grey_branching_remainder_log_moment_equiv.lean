-- Prove2me | Theorems.hex_87.hex_82.Thm_Kyprianou_Ch10_Grey_branching_remainder_log_moment_equiv
-- name    : Kyprianou.Ch10.Grey.branching_remainder_log_moment_equiv
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:39:22.799477+00:00
-- url     : https://prove2.me/theorems/8782faab-b2ad-5244-b934-cfab29791438
-- title:
--   The integrated branching remainder is finite exactly under the x-log-x condition
-- statement:
--   Use the squared small-jump bound and compare the large-jump integrand with the logarithmic moment up to the finite first moment.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (FiniteXLogX)

theorem Kyprianou.Ch10.Grey.branching_remainder_log_moment_equiv (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hM : FiniteLargeJumpFirstMoment T) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (θ : Time) (hθ : 0 < θ) :
    (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s) / s^2) ∂volume) < ⊤ ↔
    FiniteXLogX T := by sorry
