-- Prove2me | Theorems.hex_b9.hex_a9.Thm_Mata2024_Bridges_singlePolicyContinuationMean
-- name    : Mata2024.Bridges.singlePolicyContinuationMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:28.279524+00:00
-- url     : https://prove2.me/theorems/b9a9bf0b-accb-578b-a43b-5349686735f4
-- title:
--   Single Policy Continuation Mean
-- statement:
--   Single Policy Continuation Mean. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.singlePolicyContinuationMean {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (π : Policy Ω) (x q r : ℝ) (hr : 0 < r)
    (J : Measure ℝ) [IsProbabilityMeasure J] (w : ℝ→ℝ) (hmw : Measurable w)
    (B : ℝ≥0×(ℝ≥0→ℝ) → ℝ) (hmB : Measurable B)
    (hB : ∀ᵐ ω ∂P, ∀ T > (0:ℝ≥0),
        B (T,fun t => M.X t ω) =
          x+M.X T ω-leftLim (fun s : ℝ => π.L s.toNNReal ω) (T:ℝ)+
          leftLim (fun s : ℝ => π.R s.toNNReal ω) (T:ℝ))
    (hPolicy : ∀ᵐ ω ∂P,
      (Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t) ∧
      (Monotone (fun t => π.R t ω) ∧ 0 ≤ π.R 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t)) :
    let Tlaw := (expMeasure r).map Real.toNNReal
    let Dlaw := P.map (fun ω t => M.X t ω)
    let g (p : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := w (B (p.1,p.2.1)+p.2.2)
    Integrable (fun p => Real.exp (-q*(p.1:ℝ))*g p) (Tlaw.prod (Dlaw.prod J)) →
    let U (t : ℝ) (ω : Ω) := Real.exp (-(q+r)*t) *
      (∫ z, w (reserve M x π t.toNNReal ω+z) ∂J)
    ((∫ p,Real.exp (-q*(p.1:ℝ))*g p ∂Tlaw.prod (Dlaw.prod J)) =
      r*fullOccupation M (q+r) x π (fun u => ∫ z,w (u+z) ∂J)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun t => U t ω) (Ici (0:ℝ))) ∧
    Integrable (fun ω => ∫ t in Ici (0:ℝ),U t ω) P ∧
    ∃ G : Ω×ℝ→ℝ, Measurable G ∧ Integrable G (P.prod (volume.restrict (Ici (0:ℝ)))) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), G (ω,t) = U t ω := by sorry
