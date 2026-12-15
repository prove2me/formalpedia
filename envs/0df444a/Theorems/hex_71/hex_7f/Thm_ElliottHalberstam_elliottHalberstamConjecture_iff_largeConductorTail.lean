-- Prove2me | Theorems.hex_71.hex_7f.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_largeConductorTail
-- name    : ElliottHalberstam.elliottHalberstamConjecture_iff_largeConductorTail
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:52.933369+00:00
-- url     : https://prove2.me/theorems/717fa1bd-f51d-5694-9108-7e5f568e7d43
-- title:
--   EH is equivalent to large-conductor tail estimates above x^σ
-- statement:
--   Final target for any chosen σ < 1/2. Neither small moduli nor characters of polylogarithmic conductor need to be estimated again.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L277-L290

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff_largeConductorTail {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧ LargeConductorTail σ θ A B := by sorry
