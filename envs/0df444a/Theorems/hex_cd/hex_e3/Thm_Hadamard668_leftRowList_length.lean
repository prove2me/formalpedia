-- Prove2me | Theorems.hex_cd.hex_e3.Thm_Hadamard668_leftRowList_length
-- name    : Hadamard668.leftRowList_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:22:24.599098+00:00
-- url     : https://prove2.me/theorems/cde36f60-cd64-4917-9af1-8ec3a9671f32
-- title:
--   Hadamard668: left Row List length
-- statement:
--   The Hadamard668 construction uses the left Row List length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L18-L20
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L18-L20

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.leftRowList_length {a : Nat} (ha : a < 4) :
    (leftRowList a).length = 4 := by sorry
