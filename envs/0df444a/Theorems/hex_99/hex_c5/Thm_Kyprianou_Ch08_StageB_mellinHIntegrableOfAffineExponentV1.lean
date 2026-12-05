-- Prove2me | Theorems.hex_99.hex_c5.Thm_Kyprianou_Ch08_StageB_mellinHIntegrableOfAffineExponentV1
-- name    : Kyprianou.Ch08.StageB.mellinHIntegrableOfAffineExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:43:07.464742+00:00
-- url     : https://prove2.me/theorems/99c58315-f75b-563d-9a48-a4f2eb6f9f35
-- title:
--   Gamma majorant for the Mellin transform
-- statement:
--   The stated deterministic analytic bound and its consequences.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellinHIntegrableOfAffineExponentV1 (A : ℝ → ℝ) (x b ν : ℝ) (hxb : x < b) (hν : 0 < ν)
    (hAc : ContinuousOn A (Ici (0 : ℝ)))
    (hLarge : ∃ C T : ℝ, ∀ u ≥ T, b*u + C ≤ A u) :
    IntegrableOn (fun u : ℝ => Real.exp (x*u - A u) * u^(ν-1)) (Ioi (0 : ℝ)) := by sorry
