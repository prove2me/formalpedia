-- Prove2me | Theorems.hex_6d.hex_ab.Thm_NRR_BarredPermutation_inStratum_relabel_iff
-- name    : NRR.BarredPermutation.inStratum_relabel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:08.297298+00:00
-- url     : https://prove2.me/theorems/6dab0d3d-3421-5414-a7bd-d314b323e54b
-- title:
--   Barred Permutation: in Stratum relabel iff
-- statement:
--   Relabelling transports a stratum to the relabelled stratum.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L64-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Strata.lean#L64-L79

import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.inStratum_relabel_iff
    (σ : Equiv.Perm (Fin p))
    (c : BarredPermutation p) (s : Config p) :
    (c.relabel σ).InStratum (Config.relabel σ s) ↔
      c.InStratum s := by sorry
