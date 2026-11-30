-- Prove2me | Theorems.hex_c6.hex_4d.Thm_N4Code_W5Sum_le_W3primeSum
-- name    : N4Code.W5Sum_le_W3primeSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:40:59.182699+00:00
-- url     : https://prove2.me/theorems/c64df2b9-2896-4455-bf9b-36d87a814c88
-- title:
--   N4 Code: W5 Sum le W3prime Sum
-- statement:
--   The 2D domination `W5Sum ≤ W3primeSum`: `W5 ⊆ W3'` and the per-term
--   reflection comparison `lemma:cli1` (Lemma 28) (`class1_reflection_binomial_le`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2160-L2179
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2160-L2179

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.W5Sum_le_W3primeSum {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hle : count C 3 ≤ count C 6) (hpos : 0 < count C 3) :
    W5Sum C d ≤ W3primeSum C d := by sorry
