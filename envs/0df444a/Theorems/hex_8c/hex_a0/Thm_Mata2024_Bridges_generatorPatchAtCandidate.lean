-- Prove2me | Theorems.hex_8c.hex_a0.Thm_Mata2024_Bridges_generatorPatchAtCandidate
-- name    : Mata2024.Bridges.generatorPatchAtCandidate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:05:00.019706+00:00
-- url     : https://prove2.me/theorems/8ca080a4-ddec-5e33-ac6a-937bdaeb00b2
-- title:
--   GeneratorPatchAtCandidate
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.generatorPatchAtCandidate {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hMoment : Integrable (M.X 1) P) (a α r : ℝ) (ha : 0≤a) (hr : 0≤r) (haPos : ¬BV M → 0<a)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (L : ℝ≥0) (f d e w : ℝ→ℝ) (hLip : LipschitzWith L f)
    (hd : Measurable d) (h₁ : Cline1 f d) (h₂ : ¬BV M → Cline2 f d e)
    (hf : ConcaveOn ℝ univ f) (hw : ContinuousOn w (Ici 0)) (hwC : ConcaveOn ℝ (Ici 0) w)
    (hAff : ∀ x≥a,f x=f a+x-a) (hD : ∀ x≥a,d x=1 ∧ e x=0)
    (hI : ∀ x>0,Integrable (jumpIntegrand f d x) M.ν)
    (hG₀ : ∀ x∈Ioo 0 a,generator M f d e x-α*f x+r*w x=0) :
    let G (x : ℝ) := generator M f d e x-α*f x+r*w x
    let g (x : ℝ) := if a≤x then G x else 0
    Measurable g ∧ (∀ x>0,g x=G x) ∧ (∀ x≥0,ContinuousWithinAt g (Ici x) x) ∧
      (∀ B≥0,∃ C≥0,∀ x∈Icc (0:ℝ) B,|g x|≤C) ∧ ConcaveOn ℝ (Ici a) g := by sorry
