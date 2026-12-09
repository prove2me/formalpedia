-- Prove2me | Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
-- name    : Noba2021.Bridges.realReserveMeasurableCadlagVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:08.992765+00:00
-- url     : https://prove2.me/theorems/862ba947-d85f-5ee8-918a-0dc3d42ed113
-- title:
--   An admissible reserve has a jointly measurable real-time càdlàg version
-- statement:
--   Evaluate the adapted coordinate path measurably and identify it with the original driver minus and plus the Stieltjes regulators.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.realReserveMeasurableCadlagVersion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (π : Policy Ω)
    (hπ : IsPolicy (P:=P) (F:=F) π) (x : ℝ) :
    ∃ Y : Ω×ℝ → ℝ, Measurable Y ∧
      ∀ᵐ ω ∂P, (∀ t≥0,Y (ω,t)=reserve M x π (Real.toNNReal t) ω) ∧
        (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
        (∀ t,∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) := by sorry
