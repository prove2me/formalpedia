-- Prove2me | Theorems.hex_82.hex_68.Thm_Noba2021_Bridges_modelCanonicalEpisodeSpecification
-- name    : Noba2021.Bridges.modelCanonicalEpisodeSpecification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:14:06.991031+00:00
-- url     : https://prove2.me/theorems/826838ff-9661-5be4-a07f-c096d479dddf
-- title:
--   Almost-sure chronological episode facts for the actual selected barrier policy
-- statement:
--   Lift the deterministic endpoint and inactivity proof to the original model and its chosen barrier policy via its exact Stieltjes regulator representation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3f.hex_41.Thm_Noba2021_Bridges_canonicalAlternatingEpisodeFacts
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_15.hex_5a.Thm_Noba2021_Bridges_initialLowerActualPrefix
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.modelCanonicalEpisodeSpecification {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : 0<a) (U D : ℕ → Ω → WithTop ℝ≥0) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    U 0=firstAbove (lower M x) a →
    (∀ n, (∀ ω, U n ω=⊤ → D n ω=⊤) ∧ (∀ ω, D n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) →
    ∀ᵐ ω ∂P,
      let Y (t : ℝ) := if t<0 then 0 else x+M.X t.toNNReal ω
      let S (t : ℝ≥0) := LevyExtrema.SBA.runSup (fun u => -M.X u ω) t
      ∃ L R : StieltjesFunction ℝ,
        let Z (t : ℝ≥0) := Y t-L t+R t
        (∀ t<0,L t=0) ∧ (∀ t<0,R t=0) ∧
        (∀ t : ℝ≥0, L t=(barrier M a x).L t ω ∧ R t=(barrier M a x).R t ω) ∧
        (∀ t : ℝ≥0, Z t∈Icc 0 a) ∧
        (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<U 0 ω →
          L t=0 ∧ R t=max 0 (S t-x)) ∧
        (∀ (n : ℕ) (s : ℝ≥0), U n ω=(s:WithTop ℝ≥0) → Z s=a ∧ R s=leftLim R (s:ℝ) ∧
          ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<D n ω → R t=R s) ∧
        (∀ (n : ℕ) (s : ℝ≥0), D n ω=(s:WithTop ℝ≥0) → Z s=0 ∧ L s=leftLim L (s:ℝ) ∧
          ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<U (n+1) ω → L t=L s) := by sorry
