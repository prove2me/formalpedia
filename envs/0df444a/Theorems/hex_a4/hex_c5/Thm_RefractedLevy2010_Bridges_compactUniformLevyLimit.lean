-- Prove2me | Theorems.hex_a4.hex_c5.Thm_RefractedLevy2010_Bridges_compactUniformLevyLimit
-- name    : RefractedLevy2010.Bridges.compactUniformLevyLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:55.788424+00:00
-- url     : https://prove2.me/theorems/a4c5547e-f917-555d-80e9-644d9498f019
-- title:
--   A compact-uniform almost-sure limit retains Lévy increment laws and cadlag paths
-- statement:
--   A compact-uniform almost-sure limit retains Lévy increment laws and cadlag paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.compactUniformLevyLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ)
    (hF : ∀ n,IsLevyProcess (F n) P)
    (hm : ∀ n t,AEMeasurable (F n t) P) (hG : ∀ t,AEMeasurable (G t) P)
    (h0 : G 0=fun _ => 0)
    (hU : ∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G t ω) atTop (Iic T)) :
    IsLevyProcess G P  := by sorry
