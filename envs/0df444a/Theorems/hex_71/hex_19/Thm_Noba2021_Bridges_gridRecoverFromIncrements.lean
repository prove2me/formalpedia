-- Prove2me | Theorems.hex_71.hex_19.Thm_Noba2021_Bridges_gridRecoverFromIncrements
-- name    : Noba2021.Bridges.gridRecoverFromIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:32:40.008264+00:00
-- url     : https://prove2.me/theorems/7119dee8-7be4-5845-a4c0-c727e76dff19
-- title:
--   Recover a zero-start skeleton by telescoping increments
-- statement:
--   The measurable cumulative-sum map reconstructs every zero-start finite skeleton from chronological increments.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2021.Bridges.gridRecoverFromIncrements (n : ℕ) :
    ∃ G : (Fin n → ℝ) → Fin (n+1) → ℝ, Measurable G ∧
      ∀ p : Fin (n+1) → ℝ, p 0=0 → G (fun k => p k.succ-p k.castSucc)=p := by sorry
