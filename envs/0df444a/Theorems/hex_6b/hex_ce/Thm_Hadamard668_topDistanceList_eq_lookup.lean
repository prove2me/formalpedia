-- Prove2me | Theorems.hex_6b.hex_ce.Thm_Hadamard668_topDistanceList_eq_lookup
-- name    : Hadamard668.topDistanceList_eq_lookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:01:52.94525+00:00
-- url     : https://prove2.me/theorems/6bce6d6e-be67-4517-a0a1-2ab1b96a30b5
-- title:
--   Hadamard668: top Distance List eq lookup
-- statement:
--   The Hadamard668 construction uses the top Distance List eq lookup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L219-L287
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean#L219-L287

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668

theorem Hadamard668.topDistanceList_eq_lookup {t a q k : Nat}
    (ht : t < 4) (ha : a < 4) (hq : q < 4) (hk : k < 166) :
    topDistanceList t a q k = topLookupList t a q k := by sorry
