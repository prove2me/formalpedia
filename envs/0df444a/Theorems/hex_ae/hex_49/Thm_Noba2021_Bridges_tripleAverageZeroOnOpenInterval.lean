-- Prove2me | Theorems.hex_ae.hex_49.Thm_Noba2021_Bridges_tripleAverageZeroOnOpenInterval
-- name    : Noba2021.Bridges.tripleAverageZeroOnOpenInterval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:31:08.861409+00:00
-- url     : https://prove2.me/theorems/ae49d613-236a-5fd2-8d29-b9fda82c5f01
-- title:
--   Vanishing smooth triple averages identify a locally integrable function almost everywhere
-- statement:
--   Exhaust the open interval by compact subintervals; near each interior point the triple averages agree with an integrable cutoff, then apply Lebesgue differentiation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_c7.hex_3c.Thm_Noba2021_Bridges_tripleAverageLebesgueDifferentiation
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.tripleAverageZeroOnOpenInterval (f : ℝ → ℝ) (a : ℝ) (hf : LocallyIntegrableOn f (Ioi 0) volume)
    (h : ∀ x∈Ioo 0 a, ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
      A (A (A f)) x=0) :
    f =ᵐ[volume.restrict (Ioo 0 a)] (fun _ => 0) := by sorry
