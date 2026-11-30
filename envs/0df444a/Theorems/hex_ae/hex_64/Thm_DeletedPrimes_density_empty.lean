-- Prove2me | Theorems.hex_ae.hex_64.Thm_DeletedPrimes_density_empty
-- name    : DeletedPrimes.density_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T21:57:19.069853+00:00
-- url     : https://prove2.me/theorems/ae64a038-2cc0-4ba5-89c9-773fd0d63432
-- title:
--   Deleted Primes: density empty
-- statement:
--   `a_∅ = 1`.
--
--   Source: https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/RandomDeletions.lean#L104-L109
-- source:
--   https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/RandomDeletions.lean#L104-L109

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_8e.hex_10.Def_DeletedPrimes_RandomDeletions
set_option autoImplicit false
open Real Filter Topology MeasureTheory
open DeletedPrimes
noncomputable section

theorem DeletedPrimes.density_empty : density ∅ = 1 := by sorry
