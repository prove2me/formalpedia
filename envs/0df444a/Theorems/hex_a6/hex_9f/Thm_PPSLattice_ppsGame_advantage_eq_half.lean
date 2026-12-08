-- Prove2me | Theorems.hex_a6.hex_9f.Thm_PPSLattice_ppsGame_advantage_eq_half
-- name    : PPSLattice.ppsGame_advantage_eq_half
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:35:02.845402+00:00
-- url     : https://prove2.me/theorems/a69f508d-f0d0-5756-aa83-3d6ad22fb038
-- title:
--   PPS advantage as a difference of fixed-challenge games
-- statement:
--   For either challenge experiment of the published PPS game, the advantage over random guessing equals one half of the absolute difference of the adversary’s acceptance probabilities in the two fixed-challenge worlds.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Theorems 4.13 and 4.26.

import Mathlib
import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

theorem ppsGame_advantage_eq_half (payload : Bool) (E : PPS)
    (A : RestrictedDec.Adversary) (lam : ℕ) :
    |((ppsGame payload E A lam) true).toReal - 1/2| =
      |((ppsGuess payload E A lam true) true).toReal -
        ((ppsGuess payload E A lam false) true).toReal| / 2 := by sorry

end PPSLattice
