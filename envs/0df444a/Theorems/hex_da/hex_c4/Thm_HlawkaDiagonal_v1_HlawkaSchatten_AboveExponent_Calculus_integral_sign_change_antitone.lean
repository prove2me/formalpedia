-- Prove2me | Theorems.hex_da.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_antitone
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.integral_sign_change_antitone
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:39:42.07356+00:00
-- url     : https://prove2.me/theorems/dac45f07-9f08-54dc-a377-92dff3fac2cb
-- title:
--   Antitone density across a single sign change
-- statement:
--   For integrable W and W times h on [0,1], W nonnegative before c and nonpositive after c, and h antitone on (0,1], h(c) times the integral of W is at most the integral of W times h, including c=1.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/SignIntegral.lean; Git blob c3f44521bfbc40113f9f228c1754dac0ae9a5dc9; SHA-256 6bdba110d29a8dce53db56e7e814dc2d5a20095d75f28cf27e359c2f3f932324. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original theorem type and complete proof body retained; only module/public syntax and root-name packaging changed. Uses public Mathlib definitions directly; no new definitions or held project dependencies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open Set

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.integral_sign_change_antitone {W h : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t)
    (hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0)
    (hanti : AntitoneOn h (Ioc (0 : ℝ) 1))
    (hW : IntervalIntegrable W MeasureTheory.volume 0 1)
    (hWh : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1) :
    h c * (∫ t in (0 : ℝ)..1, W t) ≤ ∫ t in (0 : ℝ)..1, W t * h t := by sorry
