-- Prove2me | Theorems.hex_d5.hex_eb.Thm_PrimeGaps_overlap_sixty
-- name    : PrimeGaps.overlap_sixty
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:34.484434+00:00
-- url     : https://prove2.me/theorems/d5ebdfaa-4fd0-529c-8f0c-e0d7c2805e06
-- title:
--   Joint omission at cardinality 60
-- statement:
--   For $|S|=60$, some subset of size 55 misses classes modulo 11 and 37, or some subset of size 55 misses classes modulo 11 and 41, or some subset of size 59 misses classes modulo 37 and 41.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=2 — Adnan Ahmad, Lemma 4, special case used in Theorem 1

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.overlap_sixty : ∀ {s : Finset ℤ}, s.card = 60 → PrimeGaps.Joint s 11 37 55 ∨ PrimeGaps.Joint s 11 41 55 ∨ PrimeGaps.Joint s 37 41 59 := by sorry
