-- Prove2me | Theorems.hex_92.hex_e8.Thm_Hadamard668_coreDistance_from_pair
-- name    : Hadamard668.coreDistance_from_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:36:54.057071+00:00
-- url     : https://prove2.me/theorems/92e8eccc-bf47-5d06-9886-ae31cd1a9ff8
-- title:
--   Hadamard668: core Distance from pair
-- statement:
--   The Hadamard668 construction uses the core Distance from pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L54-L64
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L54-L64

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.coreDistance_from_pair {a b i j : Nat}
    (hpair : corePairCheckList a b = true)
    (hi : i < 166) (hj : j < 166)
    (hcond : (decide (a < b) || (a == b && decide (i < j))) = true) :
    coreDistanceReducedList a i b j = 334 := by sorry
