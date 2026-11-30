-- Prove2me | Theorems.hex_5b.hex_43.Thm_Hadamard668_topRow_hamming_eq_distance
-- name    : Hadamard668.topRow_hamming_eq_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:50:20.774625+00:00
-- url     : https://prove2.me/theorems/5b431f22-6961-46b7-b989-abe98c687a71
-- title:
--   Hadamard668: top Row hamming eq distance
-- statement:
--   The Hadamard668 construction uses the top Row hamming eq distance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L342-L368
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L342-L368

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.topRow_hamming_eq_distance {t u : Nat}
    (ht : t < 4) (hu : u < 4) :
    hammingInt (topRowList t) (topRowList u) =
      topTopDistanceList t u := by sorry
