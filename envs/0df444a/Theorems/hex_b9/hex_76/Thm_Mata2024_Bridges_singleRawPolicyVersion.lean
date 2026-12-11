-- Prove2me | Theorems.hex_b9.hex_76.Thm_Mata2024_Bridges_singleRawPolicyVersion
-- name    : Mata2024.Bridges.singleRawPolicyVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:54:53.316371+00:00
-- url     : https://prove2.me/theorems/b976fa97-117b-51e4-97e5-b2be5df0cb58
-- title:
--   Single Raw Policy Version
-- statement:
--   Single Raw Policy Version. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.singleRawPolicyVersion {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A)
    (hC : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ) → ℝ, (∀ t, Measurable (G t)) ∧
      (∀ t, ∀ᵐ ω ∂P, G t (fun s => M.X s.val ω) = A t ω) ∧
      ∃ V : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable V ∧
        (∀ (t : ℝ≥0) (Y : ℝ≥0→ℝ),
          V (t,Y) = limUnder atTop (fun n => G (d n (C n t)) (fun s => Y s.val))) ∧
        ∀ᵐ ω ∂P, ∀ t, V (t,fun s => M.X s ω) = A t ω := by sorry
