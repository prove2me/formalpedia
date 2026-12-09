-- Prove2me | Theorems.hex_8b.hex_f8.Thm_Renaud2019_Parisian_Bridges_cutoffReducesNegativeJumpGenerator
-- name    : Renaud2019.Parisian.Bridges.cutoffReducesNegativeJumpGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:04:10.870398+00:00
-- url     : https://prove2.me/theorems/8bf85617-8624-509f-92e7-8e2ede2e9192
-- title:
--   Cutoff reduces negative jump generator
-- statement:
--   The cutoff reduces negative jump generator step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.cutoffReducesNegativeJumpGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f g : ℝ → ℝ) (x : ℝ) (hfg : g ≤ f)
    (heq : g =ᶠ[𝓝 x] f)
    (hf : L.GeneratorIntegrable f x) (hg : L.GeneratorIntegrable g x) :
    L.generator g x ≤ L.generator f x := by sorry
