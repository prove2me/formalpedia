-- Prove2me | Theorems.hex_9a.hex_c4.Thm_NRR_BarredPermutation_canonicalConfig_pts
-- name    : NRR.BarredPermutation.canonicalConfig_pts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:15:26.044585+00:00
-- url     : https://prove2.me/theorems/9ac41302-68a4-5589-9162-1d08a753e003
-- title:
--   Barred Permutation: canonical Config pts
-- statement:
--   The Barred Permutation construction uses the canonical Config pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CanonicalConfiguration.lean#L50-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CanonicalConfiguration.lean#L50-L53

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.canonicalConfig_pts
    (c : BarredPermutation p) (i : Fin p) :
    c.canonicalConfig.pts i = c.canonicalPoint i := by sorry

attribute [defeq] NRR.BarredPermutation.canonicalConfig_pts
