-- Prove2me | Theorems.hex_7f.hex_60.Thm_Erdos273_reciprocal_prefixes_03
-- name    : Erdos273.reciprocal_prefixes_03
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:07:16.00882+00:00
-- url     : https://prove2.me/theorems/7f6090a9-08f4-5b2f-86e8-d508d07e5548
-- title:
--   Erdős 273 reciprocal certificate, part 03
-- statement:
--   In the reciprocal-sum certificate for Erdős problem 273, take the exponents of the primes $2,3,5,7,11,13,17,19,23$ in the half-period. A prefix specifies the exponents of the first one to four primes in that order. The certificate returns true on every branch with one of the following prefixes.
--
--   $(3, 2, 1, 0)$, $(3, 2, 1, 1)$.
--
--   The checks supply the corresponding cases of the finite certificate for the reciprocal bound below eight million.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
open Erdos273

theorem Erdos273.reciprocal_prefixes_03 :
    (fourthCertificate 3 2 1 0 = true) ∧
    (fourthCertificate 3 2 1 1 = true) := by sorry
