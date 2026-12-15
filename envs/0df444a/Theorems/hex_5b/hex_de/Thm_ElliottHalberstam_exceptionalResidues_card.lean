-- Prove2me | Theorems.hex_5b.hex_de.Thm_ElliottHalberstam_exceptionalResidues_card
-- name    : ElliottHalberstam.exceptionalResidues_card
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:27.649498+00:00
-- url     : https://prove2.me/theorems/5bdef5f3-7859-55be-9774-8e34812204ee
-- title:
--   At each modulus at most a fraction (log x)^(-2B) is discarded
-- statement:
--   At each modulus at most a fraction (log x)^(-2B) is discarded.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ResidueMeanSquare.lean#L175-L202

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.exceptionalResidues_card {x : ℝ} (hx : 2 < x) (B : ℝ) (q : ℕ) [NeZero q] :
    ((exceptionalResidues x B q).card : ℝ) * (Real.log x ^ B) ^ 2 ≤ q.totient := by sorry
