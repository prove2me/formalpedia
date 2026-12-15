-- Prove2me | Theorems.hex_84.hex_3a.Thm_Kloosterman_norm_kloosterman_le
-- name    : Kloosterman.norm_kloosterman_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:34.47302+00:00
-- url     : https://prove2.me/theorems/843a7145-da2d-505d-81d6-c0bf7036ccfd
-- title:
--   The trivial bound |K(a, b; q)| ≤ φ(q)
-- statement:
--   The trivial bound `|K(a, b; q)| ≤ φ(q)`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Basic.lean#L92-L96

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.norm_kloosterman_le (a b : ZMod q) : ‖kloosterman a b‖ ≤ q.totient := by sorry
