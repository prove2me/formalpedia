-- Prove2me | Theorems.hex_d1.hex_72.Thm_Kloosterman_norm_kloosterman_le_rpow
-- name    : Kloosterman.norm_kloosterman_le_rpow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:49.352664+00:00
-- url     : https://prove2.me/theorems/d1724de5-b3be-54be-b1e0-9a09eca963d9
-- title:
--   Kloosterman's bound
-- statement:
--   **Kloosterman's bound**: for a prime `p` and `(a, b) ≠ (0, 0)`, `|K(a, b; p)| ≤ 2 p^{3/4}`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Moments.lean#L221-L233

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]

theorem Kloosterman.norm_kloosterman_le_rpow {a b : ZMod p} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖kloosterman a b‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by sorry
