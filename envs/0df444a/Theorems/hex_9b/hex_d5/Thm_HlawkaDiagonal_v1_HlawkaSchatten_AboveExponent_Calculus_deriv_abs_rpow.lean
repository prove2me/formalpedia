-- Prove2me | Theorems.hex_9b.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_deriv_abs_rpow
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.deriv_abs_rpow
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:50:06.383738+00:00
-- url     : https://prove2.me/theorems/9bd5fa45-0db9-5a2e-a69a-de093ec6cf9c
-- title:
--   Derivative of an absolute real power
-- statement:
--   For p>2, the derivative function of x↦|x|^p equals x↦p*(|x|^(p-2)*x) everywhere.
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

open Filter
open scoped Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.deriv_abs_rpow {p : ℝ} (hp : 2 < p) :
    deriv (fun x : ℝ => |x| ^ p) = fun x => p * (|x| ^ (p - 2) * x) := by sorry
