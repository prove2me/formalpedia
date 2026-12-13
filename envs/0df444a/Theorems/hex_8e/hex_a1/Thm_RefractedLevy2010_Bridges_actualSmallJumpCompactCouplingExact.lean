-- Prove2me | Theorems.hex_8e.hex_a1.Thm_RefractedLevy2010_Bridges_actualSmallJumpCompactCouplingExact
-- name    : RefractedLevy2010.Bridges.actualSmallJumpCompactCouplingExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:49.844374+00:00
-- url     : https://prove2.me/theorems/8ea1a8fa-d031-5c06-8f41-975c37326f7b
-- title:
--   Compact-time small cutoff coupling with exact shared-PRM paths
-- statement:
--   Compact-time small cutoff coupling with exact shared-PRM paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_58.hex_d5.Def_LeanLevy_RandomMeasure_PoissonMartingale

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.actualSmallJumpCompactCouplingExact {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P) :
    let μ := (volume : Measure ℝ).prod ν
    let Cut (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | ((n:ℝ)+1)⁻¹ ≤ |z|}
    let F (n : ℕ) (t : ℝ≥0) := (Ioc (0:ℝ) (t:ℝ) ×ˢ Cut n).indicator (fun z : ℝ × ℝ => z.2)
    ∃ (M : ℕ → ℝ≥0 → Ω → ℝ) (ι : ℕ → ℕ) (G : ℝ≥0 → Ω → ℝ),
      StrictMono ι ∧
      (∀ n t,Measurable (M n t)) ∧ (∀ t,Measurable (G t)) ∧
      (∀ n t, ∃ hf : MemLp (F n t) 2 μ,
        M n t =ᵐ[P] compensatedPoissonIntegral hd (hf.toLp (F n t))) ∧
      (∀ n t ω,M n t ω = -(∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ Cut n,ENNReal.ofReal (-z.2) ∂poissonRandomMeasure K J ω).toReal
        - (t:ℝ)*(∫ y in Cut n,y ∂ν)) ∧
      ∀ᵐ ω ∂P,∀ T : ℝ≥0,
        TendstoUniformlyOn (fun n t => M (ι n) t ω) (fun t => G t ω) atTop (Iic T)  := by sorry
