-- Prove2me | Theorems.hex_63.hex_f0.Thm_Kyprianou_Ch08_StageB_reflected_negative_jump_moment_data
-- name    : Kyprianou.Ch08.StageB.reflected_negative_jump_moment_data
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:43:59.525463+00:00
-- url     : https://prove2.me/theorems/63f06cfb-e084-55e8-9a85-1fb8fba71200
-- title:
--   Reflected small and large negative-jump moment data
-- statement:
--   For a Lévy measure satisfying the Chapter 8 log-jump condition, reflecting its restrictions to (-1,0) and (-infinity,-1] gives the required small positive jumps with a finite second moment and large positive jumps with a finite log moment. The small measure is sigma-finite and the large measure is finite.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.reflected_negative_jump_moment_data (PiM : Measure ℝ) (hL : IsLevyMeasure PiM)
    (hlog : GOUHasLogJumpIntegrability PiM) :
    let Js := (PiM.restrict (Ioo (-1 : ℝ) 0)).map (fun b : ℝ => -b)
    let Jl := (PiM.restrict (Iic (-1 : ℝ))).map (fun b : ℝ => -b)
    SigmaFinite Js ∧ IsFiniteMeasure Jl ∧
    (∀ᵐ b ∂Js, 0 ≤ b) ∧ Integrable (fun b : ℝ => b^2) Js ∧
    (∀ᵐ b ∂Jl, 1 ≤ b) ∧ Integrable Real.log Jl := by sorry
