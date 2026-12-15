-- Prove2me | Theorems.hex_d7.hex_4d.Thm_Kloosterman_kloosterman_zero_right
-- name    : Kloosterman.kloosterman_zero_right
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:33.075226+00:00
-- url     : https://prove2.me/theorems/d74d9242-4779-5261-88d6-2883f413e8f7
-- title:
--   For a prime modulus and a ≠ 0, K(a, 0; p) = −1 (a Ramanujan sum)
-- statement:
--   For a prime modulus and `a ≠ 0`, `K(a, 0; p) = −1` (a Ramanujan sum).
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Basic.lean#L102-L126

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_zero_right {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    kloosterman a 0 = -1 := by sorry
