-- Prove2me | Theorems.hex_ae.hex_04.Thm_ElliottHalberstam_E_le_trivial
-- name    : ElliottHalberstam.E_le_trivial
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:18.958716+00:00
-- url     : https://prove2.me/theorems/ae0413fd-2afa-55dd-b1fd-d21f46fe521c
-- title:
--   A trivial bound for the discrepancy E(n; q)
-- statement:
--   For `n : ℕ` and `q ≥ 1`, the maximal discrepancy `E(n; q)` of primes up to `n` in reduced residue classes mod `q` is at most `(n/q + 1) + 2n/φ(q)`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L91-L117

import Mathlib
import Definitions.hex_2f.hex_12.Def_EH_ThetaFormMore
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.E_le_trivial (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    E n q ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by sorry
