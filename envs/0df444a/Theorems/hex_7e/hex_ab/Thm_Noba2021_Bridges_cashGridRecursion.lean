-- Prove2me | Theorems.hex_7e.hex_ab.Thm_Noba2021_Bridges_cashGridRecursion
-- name    : Noba2021.Bridges.cashGridRecursion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:29:40.246213+00:00
-- url     : https://prove2.me/theorems/7eab3f3b-34af-595d-8639-421ae3ae64be
-- title:
--   Discrete double reflection on an adapted grid
-- statement:
--   Clipping successive positions constructs two monotone adapted cumulative cash paths.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.cashGridRecursion {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → ℝ) (hY : Adapted F Y) (a : ℝ) (ha : 0 < a) :
    ∃ L R : ℕ → Ω → ℝ,
      Adapted F L ∧ Adapted F R ∧
      (∀ ω, Monotone (fun i => L i ω) ∧ Monotone (fun i => R i ω)) ∧
      (∀ ω, L 0 ω = max 0 (Y 0 ω-a) ∧ R 0 ω = max 0 (-Y 0 ω)) ∧
      (∀ i ω, Y i ω-L i ω+R i ω ∈ Icc 0 a) ∧
      ∀ i ω,
        L (i+1) ω-L i ω = max 0 (Y (i+1) ω-L i ω+R i ω-a) ∧
        R (i+1) ω-R i ω = max 0 (-(Y (i+1) ω-L i ω+R i ω)) ∧
        Y (i+1) ω-L (i+1) ω+R (i+1) ω =
          min a (max 0 (Y (i+1) ω-L i ω+R i ω)) := by sorry
