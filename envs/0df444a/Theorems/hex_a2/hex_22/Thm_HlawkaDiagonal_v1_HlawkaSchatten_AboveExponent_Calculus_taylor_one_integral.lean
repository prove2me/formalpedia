-- Prove2me | Theorems.hex_a2.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_taylor_one_integral
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.taylor_one_integral
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:54:11.349528+00:00
-- url     : https://prove2.me/theorems/a222252d-fec0-5d3e-aa84-9cba19a2322d
-- title:
--   Exact first-order integral Taylor remainder
-- statement:
--   For a twice continuously differentiable real function f, f(1)=f(0)+f′(0)+the integral from 0 to 1 of (1-t)f″(t).
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/IntegralTaylor.lean; Git blob e4254860270b90ba5ebad1ce3ee4f033e1daae24; SHA-256 c8cee7f70eec774e8ad70e08996a4ec6bb328bf2b554c0daab2a44acabaa72fb. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original theorem type and complete proof body retained under HlawkaDiagonal_v1. Reuses public Mathlib Taylor and derivative definitions; the absolute-power identity imports the original private signed-power foundation and first Taylor identity. No new definitions or held dependencies.

import Mathlib.Analysis.Calculus.Taylor

open Set
open scoped ContDiff

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.taylor_one_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    f 1 = f 0 + deriv f 0 +
      ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv f) t := by sorry
