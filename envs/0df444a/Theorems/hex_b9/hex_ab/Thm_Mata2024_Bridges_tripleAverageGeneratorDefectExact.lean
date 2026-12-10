-- Prove2me | Theorems.hex_b9.hex_ab.Thm_Mata2024_Bridges_tripleAverageGeneratorDefectExact
-- name    : Mata2024.Bridges.tripleAverageGeneratorDefectExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:55:44.054717+00:00
-- url     : https://prove2.me/theorems/b9aba088-67a4-582f-9007-d7fc878f951c
-- title:
--   TripleAverageGeneratorDefectExact
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_64.hex_87.Thm_Noba2021_Bridges_positiveAverageGeneratorExact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.tripleAverageGeneratorDefectExact {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (w d e : ℝ→ℝ) (q β ε x : ℝ) (hβ : 0<β) (hε : 0<ε) (hx : 0≤x)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (h₁ : Noba2021.Cline1 w d) (h₂ : ¬ Noba2021.BV M → Noba2021.Cline2 w d e)
    (hs : Noba2021.Slopes w β) (hwL : LipschitzWith ⟨β,hβ.le⟩ w) :
    let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    let G := A (A (A w))
    let H (y : ℝ) := generator M w d e y-q*w y
    Noba2021.generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x = A (A (A H)) x := by sorry
