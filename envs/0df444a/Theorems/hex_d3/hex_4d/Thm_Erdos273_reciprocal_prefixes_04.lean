-- Prove2me | Theorems.hex_d3.hex_4d.Thm_Erdos273_reciprocal_prefixes_04
-- name    : Erdos273.reciprocal_prefixes_04
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:08:00.014192+00:00
-- url     : https://prove2.me/theorems/d34dd060-3a22-44d7-be79-5909775c3010
-- title:
--   Erdős 273 reciprocal certificate, part 04
-- statement:
--   In the reciprocal-sum certificate for Erdős problem 273, take the exponents of the primes $2,3,5,7,11,13,17,19,23$ in the half-period. A prefix specifies the exponents of the first one to four primes in that order. The certificate returns true on every branch with one of the following prefixes.
--
--   $(3, 2, 1, 2)$, $(3, 2, 1, 3)$, $(3, 2, 1, 4)$, $(3, 2, 2)$, $(3, 2, 3)$, $(3, 2, 4)$, $(3, 2, 5)$, $(3, 2, 6)$.
--
--   The checks supply the corresponding cases of the finite certificate for the reciprocal bound below eight million.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
open Erdos273

theorem Erdos273.reciprocal_prefixes_04 :
    (fourthCertificate 3 2 1 2 = true) ∧
    (fourthCertificate 3 2 1 3 = true) ∧
    (fourthCertificate 3 2 1 4 = true) ∧
    (tripleCertificate 3 2 2 = true) ∧
    (tripleCertificate 3 2 3 = true) ∧
    (tripleCertificate 3 2 4 = true) ∧
    (tripleCertificate 3 2 5 = true) ∧
    (tripleCertificate 3 2 6 = true) := by sorry
