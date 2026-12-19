-- Prove2me | Theorems.hex_a2.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_contDiff_two_abs_rpow
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.contDiff_two_abs_rpow
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:50:49.369323+00:00
-- url     : https://prove2.me/theorems/a243d2bc-4cf7-56d2-8a2c-e20ee36c3bce
-- title:
--   Second continuous differentiability of an absolute power
-- statement:
--   For p>2, x↦|x|^p is twice continuously differentiable on all real numbers, including zero.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/SignedPower.lean; Git blob 84e23491ccac69218bfcf1984ca86fb0281b617a; SHA-256 9cde84ab90f3e7bf8947702425a129806184321cf0e08a8810d1cd8343260519. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and complete proof body retained under HlawkaDiagonal_v1. Earlier original signed-power lemmas are imported through their accepted private interfaces; Mathlib definitions reused unchanged. No held dependencies or copied norm/data definitions.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_e7.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedPowerSlope
import Theorems.hex_f1.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_contDiff_signedPowerSlope
import Theorems.hex_9b.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_deriv_abs_rpow

open Filter
open scoped Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.contDiff_two_abs_rpow {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (fun x : ℝ => |x| ^ p) := by sorry
