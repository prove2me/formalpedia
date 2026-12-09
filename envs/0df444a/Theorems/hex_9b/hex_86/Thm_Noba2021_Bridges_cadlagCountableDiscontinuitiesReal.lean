-- Prove2me | Theorems.hex_9b.hex_86.Thm_Noba2021_Bridges_cadlagCountableDiscontinuitiesReal
-- name    : Noba2021.Bridges.cadlagCountableDiscontinuitiesReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:55.497575+00:00
-- url     : https://prove2.me/theorems/9b861765-3c7c-57f1-a724-f79cb2c4b524
-- title:
--   A real right-continuous path with left limits has only countably many discontinuities
-- statement:
--   At each fixed minimum jump size, the jump times are isolated on the right, and their countable union contains every discontinuity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cadlagCountableDiscontinuitiesReal (f : ℝ → ℝ)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hl : ∀ x, ∃ l : ℝ, Tendsto f (𝓝[<] x) (𝓝 l)) :
    {x : ℝ | ¬ ContinuousAt f x}.Countable := by sorry
