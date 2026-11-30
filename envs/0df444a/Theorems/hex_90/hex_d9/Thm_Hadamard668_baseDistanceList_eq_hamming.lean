-- Prove2me | Theorems.hex_90.hex_d9.Thm_Hadamard668_baseDistanceList_eq_hamming
-- name    : Hadamard668.baseDistanceList_eq_hamming
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:01:32.247441+00:00
-- url     : https://prove2.me/theorems/90d9b0f3-095c-497b-aa46-a7993a14c5fb
-- title:
--   Hadamard668: base Distance List eq hamming
-- statement:
--   The Hadamard668 construction uses the base Distance List eq hamming property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L64-L69
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L64-L69

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668

theorem Hadamard668.baseDistanceList_eq_hamming {a b q k : Nat} {right : Bool}
    (hk : k < 166) :
    baseDistanceList a b q right k =
      hammingInt ((bases668[a]!)[q]!)
        (shiftList right k ((bases668[b]!)[q]!)) := by sorry
