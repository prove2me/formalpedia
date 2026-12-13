-- Prove2me | Theorems.hex_da.hex_d3.Thm_RefractedLevy2010_Bridges_jumpCutoffStrongApprox
-- name    : RefractedLevy2010.Bridges.jumpCutoffStrongApprox
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:57.71986+00:00
-- url     : https://prove2.me/theorems/dad35c0c-65e4-5906-ba80-6f54edcdc13b
-- title:
--   Actual cutoff Lévy jump drivers on one common space converge on every compact time horizon
-- statement:
--   Actual cutoff Lévy jump drivers on one common space converge on every compact time horizon.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.jumpCutoffStrongApprox {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (c : ℝ) :
    let r (n : ℕ) := ((n:ℝ)+1)⁻¹
    let S (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | r n ≤ |z|}
    let d (n : ℕ) := c-∫ y in S n,y ∂ν
    ∃ (ι : ℕ → ℕ) (F : ℕ → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ),
      StrictMono ι ∧
      (∀ n,IsLevyProcess (F n) P) ∧
      (∀ n t,Measurable (F n t)) ∧
      (∀ t,Measurable (G t)) ∧ G 0=(fun _ => 0) ∧
      (∀ᵐ ω ∂P,∀ n,Antitone (fun t => F n t ω-d (ι n)*(t:ℝ))) ∧
      (∀ᵐ ω ∂P,∀ T,TendstoUniformlyOn (fun n t => F n t ω) (fun t => G t ω) atTop (Iic T)) ∧
      ∀ n t θ,0≤θ → Integrable (fun ω => Real.exp (θ*F n t ω)) P ∧
        (∫ ω,Real.exp (θ*F n t ω) ∂P)
        =Real.exp ((t:ℝ)*laplaceExponent c 0 (ν.restrict (Iic (-r (ι n)))) θ)  := by sorry
