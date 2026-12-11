-- Prove2me | Theorems.hex_7c.hex_17.Thm_Mata2024_Bridges_switchRestartWordRectangle
-- name    : Mata2024.Bridges.switchRestartWordRectangle
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:12:10.74866+00:00
-- url     : https://prove2.me/theorems/7c170afe-25a5-53c9-a755-5a16c7601002
-- title:
--   Switch Restart Word Rectangle
-- statement:
--   Switch Restart Word Rectangle. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchRestartWordRectangle {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (n : ℕ) (u : Fin n → E) (F : ℕ → Set ℝ≥0)
    (hF : ∀ k < n, MeasurableSet (F k)) (A : Set ℝ≥0) (hA : MeasurableSet A) :
    let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
    let B : Set Ω := {ω | S.state 1 ω = j}
    let K : Set (ℕ → E×ℝ≥0) := {z | ∀ k : Fin n, (z k).1 = u k ∧ (z k).2 ∈ F k}
    ((S.Pmap i).restrict B).map (fun ω => (S.hold 0 ω,G 1 ω)) (A ×ˢ K) =
      (((S.Pmap i).restrict B).map (S.hold 0)) A * ((S.Pmap j).map (G 0)) K := by sorry
