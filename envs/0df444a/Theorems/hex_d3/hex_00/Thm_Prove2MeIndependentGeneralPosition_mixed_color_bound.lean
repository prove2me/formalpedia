-- Prove2me | Theorems.hex_d3.hex_00.Thm_Prove2MeIndependentGeneralPosition_mixed_color_bound
-- name    : Prove2MeIndependentGeneralPosition.mixed_color_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:41:01.550352+00:00
-- url     : https://prove2.me/theorems/d300a27d-498f-52b2-bcdc-647e0f8f51c6
-- title:
--   Mixed bound with ordinary complement chromatic number
-- statement:
--   The independent general-position chromatic number of G plus the ordinary chromatic number of its complement is at most n+1. [Original source](https://arxiv.org/html/2408.13494v2#S9) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/general-position-nordhaus-gaddum/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/general-position-nordhaus-gaddum/AUDIT.md)
-- source:
--   Chandran, Di Stefano, Haritha, Thomas and Tuite, Conjecture 9.3, https://arxiv.org/html/2408.13494v2#S9

import Definitions.hex_7c.hex_99.Def_Prove2MeIndependentGeneralPosition

open Prove2MeIndependentGeneralPosition

open scoped BigOperators

theorem Prove2MeIndependentGeneralPosition.mixed_color_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    ordinary Gᶜ + gamma G ≤ n + 1 := by sorry
