-- Prove2me | Theorems.hex_b6.hex_5d.Thm_Hadamard668_hammingInt_cons
-- name    : Hadamard668.hammingInt_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:30:09.515993+00:00
-- url     : https://prove2.me/theorems/b65d7430-5984-5a6b-9eb5-63dc07907559
-- title:
--   Hadamard668: hamming Int cons
-- statement:
--   The Hadamard668 construction uses the hamming Int cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L106-L109
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean#L106-L109

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668

theorem Hadamard668.hammingInt_cons (x y : ℤ) (xs ys : List ℤ) :
    hammingInt (x :: xs) (y :: ys) =
      (if x == y then 0 else 1) + hammingInt xs ys := by sorry
