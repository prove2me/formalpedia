-- Prove2me | Theorems.hex_d5.hex_89.Thm_Hadamard668_coreDistance_reduced_334
-- name    : Hadamard668.coreDistance_reduced_334
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:38:09.304702+00:00
-- url     : https://prove2.me/theorems/d589c71d-08c3-48a7-b6cb-a79e86ef28a7
-- title:
--   Hadamard668: core Distance reduced 334
-- statement:
--   The Hadamard668 construction uses the core Distance reduced 334 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L66-L97
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L66-L97

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.coreDistance_reduced_334 {a b i j : Nat}
    (ha : a < 4) (hb : b < 4)
    (hi : i < 166) (hj : j < 166)
    (hcond : a < b ∨ (a = b ∧ i < j)) :
    coreDistanceReducedList a i b j = 334 := by sorry
