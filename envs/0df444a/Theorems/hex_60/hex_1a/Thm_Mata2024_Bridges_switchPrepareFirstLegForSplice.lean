-- Prove2me | Theorems.hex_60.hex_1a.Thm_Mata2024_Bridges_switchPrepareFirstLegForSplice
-- name    : Mata2024.Bridges.switchPrepareFirstLegForSplice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:19.92585+00:00
-- url     : https://prove2.me/theorems/601ad68f-04c8-5ce3-93d8-a813ac129c15
-- title:
--   Switch Prepare First Leg For Splice
-- statement:
--   Switch Prepare First Leg For Splice. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchPrepareFirstLegForSplice {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ) :
    ∃ (L R B : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (O P : ℝ≥0→Ω→ℝ),
      Measurable L ∧ Measurable R ∧ Measurable B ∧
      Adapted (S.Fmap i) O ∧ Adapted (S.Fmap i) P ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        O t ω = L (t,S.driver (0,i) ω) ∧ P t ω = R (t,S.driver (0,i) ω)) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ t,
        L (t,fun s => (S.single i).X s ω) = ρ.L t ω ∧ R (t,fun s => (S.single i).X s ω) = ρ.R t ω) ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
        B (T,fun t => (S.single i).X t ω) =
          x+(S.single i).X T ω-leftLim (fun a : ℝ => ρ.L a.toNNReal ω) (T:ℝ)+
          leftLim (fun a : ℝ => ρ.R a.toNNReal ω) (T:ℝ)) ∧
      (∀ᵐ ω ∂S.Pmap i,
        let L' (t : ℝ≥0) := L (t,S.driver (0,i) ω)
        let R' (t : ℝ≥0) := R (t,S.driver (0,i) ω)
        Monotone L' ∧ Monotone R' ∧ 0 ≤ L' 0 ∧ 0 ≤ R' 0 ∧
          (∀ t, ContinuousWithinAt L' (Ici t) t) ∧ (∀ t, ContinuousWithinAt R' (Ici t) t) ∧
          ∀ t, 0 ≤ x+S.driver (0,i) ω t-L' t+R' t) ∧
      let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
      let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
      let y (ω : Ω) := x+S.X (S.hold 0 ω) ω-l ω+r ω
      Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,r ω,y ω,S.state 1 ω) else (0,0,0,i)) ∧
        ∀ᵐ ω ∂S.Pmap i, y ω = B (S.hold 0 ω,S.driver (0,i) ω)+S.mark (0,i,S.state 1 ω) ω := by sorry
