-- Prove2me | Theorems.hex_64.hex_90.Thm_NRR_BarredPermutation_canonicalConfig_mem_stratum
-- name    : NRR.BarredPermutation.canonicalConfig_mem_stratum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:07.262273+00:00
-- url     : https://prove2.me/theorems/649008b8-5be1-5dd8-b6f3-08bdbf2df3b1
-- title:
--   Barred Permutation: canonical Config mem stratum
-- statement:
--   The Barred Permutation construction uses the canonical Config mem stratum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L46-L61
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L46-L61

import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.canonicalConfig_mem_stratum (c : BarredPermutation p) :
    c.InStratum c.canonicalConfig := by sorry
