-- Prove2me | Theorems.hex_49.hex_35.Thm_ElliottHalberstam_sum_abs_EPrimitive_sub_ELarge_saving
-- name    : ElliottHalberstam.sum_abs_EPrimitive_sub_ELarge_saving
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:52.748274+00:00
-- url     : https://prove2.me/theorems/49350fe7-6f95-5545-93d0-aee9d921c21d
-- title:
--   Dropping small-conductor characters is negligible on average
-- statement:
--   Even the sum of absolute changes in the maxima is negligible.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean#L151-L161

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_abs_EPrimitive_sub_ELarge_saving {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, |EPrimitive x q - ELarge x D q| ≤ K * x / Real.log x ^ A := by sorry
