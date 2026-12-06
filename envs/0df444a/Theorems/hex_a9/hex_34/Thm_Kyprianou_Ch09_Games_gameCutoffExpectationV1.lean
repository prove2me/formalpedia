-- Prove2me | Theorems.hex_a9.hex_34.Thm_Kyprianou_Ch09_Games_gameCutoffExpectationV1
-- name    : Kyprianou.Ch09.Games.gameCutoffExpectationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:51:12.877721+00:00
-- url     : https://prove2.me/theorems/a9340f72-17b5-5c09-8fba-29ebe48f3307
-- title:
--   Dominated cutoff convergence for the expected Dynkin payoff
-- statement:
--   Given a common integrable envelope and the terminal compatibility on double infinity, expected cutoff gains converge to the true expected game payoff.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Theorems.hex_e3.hex_9e.Thm_Kyprianou_Ch09_Games_gameCutoffPathTendstoV1
import Theorems.hex_f4.hex_da.Thm_Kyprianou_Ch09_Games_gameCutoffComparisonV1

open Set Filter Topology MeasureTheory
open Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.Games.gameCutoffExpectationV1 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (L H U : ℝ≥0 → Ω → ℝ)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (terminal : Ω → ℝ) (M : Ω → ℝ) (hM : Integrable M P)
    (hdom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ‖L t w‖ ≤ M w ∧ ‖H t w‖ ≤ M w ∧ ‖U t w‖ ≤ M w)
    (hm : ∀ n : ℕ, let T := fun w => gameCap (τ w) (σ w) n
      AEMeasurable (fun w => L (T w) w) P ∧
      AEMeasurable (fun w => H (T w) w) P ∧ AEMeasurable (fun w => U (T w) w) P)
    (hterm : ∀ᵐ w ∂P, τ w = ⊤ → σ w = ⊤ →
      Tendsto (fun t : ℝ≥0 => U t w) atTop (𝓝 (terminal w))) :
    let B := fun n : ℕ => fun w : Ω =>
      cappedGamePayoff (fun t => L t w) (fun t => H t w) (fun t => U t w) (τ w) (σ w) n
    let G := fun w : Ω => pathGamePayoff (fun t => L t w) (fun t => H t w)
      (terminal w) (τ w) (σ w)
    (∀ n, Integrable (B n) P) ∧ Integrable G P ∧
      Tendsto (fun n => ∫ w, B n w ∂P) atTop (𝓝 (∫ w, G w ∂P)) := by sorry
