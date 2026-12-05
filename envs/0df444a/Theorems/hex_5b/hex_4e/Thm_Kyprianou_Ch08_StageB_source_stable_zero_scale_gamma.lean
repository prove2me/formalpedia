-- Prove2me | Theorems.hex_5b.hex_4e.Thm_Kyprianou_Ch08_StageB_source_stable_zero_scale_gamma
-- name    : Kyprianou.Ch08.StageB.source_stable_zero_scale_gamma
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:15:29.985088+00:00
-- url     : https://prove2.me/theorems/5b4ed0a7-6f5b-5654-b03f-9a5019dcf4a0
-- title:
--   Zero-discount scale for the spectrally negative stable exponent
-- statement:
--   The zero-discount scale function for the positive Laplace exponent $\psi(\beta)=\beta^\alpha$, $\alpha>1$, is $x^{\alpha-1}/\Gamma(\alpha)$ at every positive $x$.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set
open Kyprianou.Ch08
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_stable_zero_scale_gamma (α : ℝ) (ha : 1 < α) (W : ℝ → ℝ)
    (hw : IsQScale (fun v : ℝ => v ^ α) 0 W) :
    ∀ x : ℝ, 0 < x → W x = x ^ (α - 1) / Real.Gamma α := by sorry
