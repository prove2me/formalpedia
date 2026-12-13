-- Prove2me | Theorems.hex_9c.hex_a5.Thm_KLP2012_Bridges_refractionRightContinuousPassage
-- name    : KLP2012.Bridges.refractionRightContinuousPassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:34:18.591132+00:00
-- url     : https://prove2.me/theorems/9ca57a92-3c73-5521-b759-fc94196c9958
-- title:
--   Strict passage for an adapted right-continuous process is a stopping time
-- statement:
--   Strict passage for an adapted right-continuous process is a stopping time.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Definitions.hex_a8.hex_98.Def_PerfCorrMSQ_NaturalFiltration
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter
open RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology

theorem KLP2012.Bridges.refractionRightContinuousPassage {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) (a : ℝ) :
    IsStoppingTime 𝓕 (fun ω => (upper U a ω : WithTop ℝ≥0)) ∧
    IsStoppingTime 𝓕 (fun ω => (lower U a ω : WithTop ℝ≥0))  := by sorry
