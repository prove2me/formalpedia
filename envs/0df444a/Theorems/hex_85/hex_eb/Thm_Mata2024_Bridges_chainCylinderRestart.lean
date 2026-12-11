-- Prove2me | Theorems.hex_85.hex_eb.Thm_Mata2024_Bridges_chainCylinderRestart
-- name    : Mata2024.Bridges.chainCylinderRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:14:13.185977+00:00
-- url     : https://prove2.me/theorems/85ebb993-8da7-5666-b224-56a2eb997b51
-- title:
--   Finite chain cylinder law after a switching epoch
-- statement:
--   Finite chain cylinder law after a switching epoch. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.chainCylinderRestart {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (m : ℕ) (c : ℕ → E) (ψ : ℕ → ℝ → ℝ≥0∞) (hψ : ∀ k, Measurable (ψ k))
    (W : (Fin (m+1)→E)×(Fin m→ℝ≥0) → ℝ≥0∞) (hW : Measurable W) :
    ∀ n : ℕ,
    (∫⁻ ω in {ω | S.state m ω = c 0},
      W (chainHistory S m ω) *
      (∏ k ∈ Finset.range n,
        (if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0)) ∂S.Pmap i)
    = (∫⁻ ω in {ω | S.state m ω = c 0}, W (chainHistory S m ω) ∂S.Pmap i) *
      (∏ k ∈ Finset.range n,
        if c k = c (k+1) then 0 else
        ENNReal.ofReal (S.rate (c k) (c (k+1)) / exitRate S (c k)) *
          ∫⁻ t, ψ k t ∂expMeasure (exitRate S (c k))) := by sorry
