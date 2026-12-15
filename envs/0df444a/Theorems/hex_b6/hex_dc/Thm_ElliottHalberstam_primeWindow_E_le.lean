-- Prove2me | Theorems.hex_b6.hex_dc.Thm_ElliottHalberstam_primeWindow_E_le
-- name    : ElliottHalberstam.primeWindow_E_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:50.626667+00:00
-- url     : https://prove2.me/theorems/b6dc28f8-2ae2-5de2-8fa0-0f1ec281f66c
-- title:
--   On the window above x^σ, the maximum discrepancy is at most 12 log x times x^(1-σ)
-- statement:
--   On the window above x^σ, the maximum discrepancy is at most 12 log x times x^(1-σ).
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean#L15-L39

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primeWindow_E_le {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) :
    E x q ≤ 12 * Real.log x * (x : ℝ) ^ (1 - σ) := by sorry
