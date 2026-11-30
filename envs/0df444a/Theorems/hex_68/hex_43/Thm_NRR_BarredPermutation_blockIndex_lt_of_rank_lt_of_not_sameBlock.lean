-- Prove2me | Theorems.hex_68.hex_43.Thm_NRR_BarredPermutation_blockIndex_lt_of_rank_lt_of_not_sameBlock
-- name    : NRR.BarredPermutation.blockIndex_lt_of_rank_lt_of_not_sameBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:22.757683+00:00
-- url     : https://prove2.me/theorems/68434fd6-f473-472d-af7d-e23574722a16
-- title:
--   Barred Permutation: block Index lt of rank lt of not same Block
-- statement:
--   The Barred Permutation construction uses the block Index lt of rank lt of not same Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L27-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L27-L36

import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.blockIndex_lt_of_rank_lt_of_not_sameBlock
    (c : BarredPermutation p) {i j : Fin p}
    (hij : (c.rank i).1 < (c.rank j).1)
    (hblock : ¬ c.SameBlock i j) :
    c.blockIndex i < c.blockIndex j := by sorry
