-- Prove2me | Theorems.hex_93.hex_bf.Thm_NRR_BarredPermutation_orientationSign_eq_one_or_neg_one
-- name    : NRR.BarredPermutation.orientationSign_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:53.814035+00:00
-- url     : https://prove2.me/theorems/93bff0c3-1840-5072-ada5-01298f954b27
-- title:
--   Barred Permutation: orientation Sign eq one or neg one
-- statement:
--   Every chosen orientation is represented by one of the two units `1` and `-1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L36-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L36-L39

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.orientationSign_eq_one_or_neg_one (c : BarredPermutation p) :
    c.orientationSign = 1 ∨ c.orientationSign = -1 := by sorry
