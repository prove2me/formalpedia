-- Prove2me | Theorems.hex_68.hex_d9.Thm_NRR_BarredPermutation_blockIndex_mono
-- name    : NRR.BarredPermutation.blockIndex_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:17:00.953062+00:00
-- url     : https://prove2.me/theorems/68d9a438-a69d-5563-85b4-b1896e8163e5
-- title:
--   Barred Permutation: block Index mono
-- statement:
--   The Barred Permutation construction uses the block Index mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L17-L25
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L17-L25

import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.blockIndex_mono
    (c : BarredPermutation p) {i j : Fin p}
    (hij : (c.rank i).1 ≤ (c.rank j).1) :
    c.blockIndex i ≤ c.blockIndex j := by sorry
