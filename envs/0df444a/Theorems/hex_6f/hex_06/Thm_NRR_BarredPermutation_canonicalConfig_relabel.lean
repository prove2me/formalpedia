-- Prove2me | Theorems.hex_6f.hex_06.Thm_NRR_BarredPermutation_canonicalConfig_relabel
-- name    : NRR.BarredPermutation.canonicalConfig_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:55.950425+00:00
-- url     : https://prove2.me/theorems/6f06f44c-d08f-511d-a3da-17d0a9f6905c
-- title:
--   Barred Permutation: canonical Config relabel
-- statement:
--   The Barred Permutation construction uses the canonical Config relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CanonicalConfiguration.lean#L55-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CanonicalConfiguration.lean#L55-L65

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.canonicalConfig_relabel
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel σ).canonicalConfig =
      Config.relabel σ c.canonicalConfig := by sorry
