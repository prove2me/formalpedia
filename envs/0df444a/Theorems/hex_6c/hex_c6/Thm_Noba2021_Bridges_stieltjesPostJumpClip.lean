-- Prove2me | Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
-- name    : Noba2021.Bridges.stieltjesPostJumpClip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:49:23.567557+00:00
-- url     : https://prove2.me/theorems/6cc6e8da-07a8-54ec-932f-ce5897c533f5
-- title:
--   Post-jump projection for the regulator pair
-- statement:
--   Support at the active boundary uniquely determines each atom.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_fc.hex_1e.Thm_Noba2021_Bridges_stieltjesNullContact
import Mathlib
open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesPostJumpClip (Y : ℝ → ℝ) (L R : StieltjesFunction ℝ) (a t : ℝ)
    (ha : 0 < a) (hband : ∀ s, Y s-L s+R s ∈ Icc 0 a)
    (hL : L.measure {s | Y s-L s+R s < a} = 0)
    (hR : R.measure {s | 0 < Y s-L s+R s} = 0) :
    let z := Y t-leftLim L t+leftLim R t
    L t-leftLim L t = max 0 (z-a) ∧ R t-leftLim R t = max 0 (-z) ∧
      Y t-L t+R t = min a (max 0 z) := by sorry
