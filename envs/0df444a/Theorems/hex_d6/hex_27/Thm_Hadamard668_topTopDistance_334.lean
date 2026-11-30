-- Prove2me | Theorems.hex_d6.hex_27.Thm_Hadamard668_topTopDistance_334
-- name    : Hadamard668.topTopDistance_334
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:50:44.374336+00:00
-- url     : https://prove2.me/theorems/d62791b2-cee3-5d1b-85d6-300401c0e300
-- title:
--   Hadamard668: top Top Distance 334
-- statement:
--   The Hadamard668 construction uses the top Top Distance 334 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L423-L431
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L423-L431

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.topTopDistance_334 {t u : Nat}
    (ht : t < 4) (hu : u < 4) (htu : t < u) :
    topTopDistanceList t u = 334 := by sorry
