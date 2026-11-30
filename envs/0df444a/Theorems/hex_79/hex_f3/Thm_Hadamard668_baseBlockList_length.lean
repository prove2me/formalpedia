-- Prove2me | Theorems.hex_79.hex_f3.Thm_Hadamard668_baseBlockList_length
-- name    : Hadamard668.baseBlockList_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:22:07.336593+00:00
-- url     : https://prove2.me/theorems/79f3f498-e82d-5568-8f65-bdc625ec4063
-- title:
--   Hadamard668: base Block List length
-- statement:
--   The Hadamard668 construction uses the base Block List length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L22-L24
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L22-L24

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.baseBlockList_length {a q : Nat} (ha : a < 4) (hq : q < 4) :
    (baseBlockList a q).length = 166 := by sorry
