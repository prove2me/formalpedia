-- Prove2me | Theorems.hex_9a.hex_01.Thm_Erdos273_reciprocal_prefixes_08
-- name    : Erdos273.reciprocal_prefixes_08
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:07:23.12448+00:00
-- url     : https://prove2.me/theorems/9a0133de-c20c-525c-884d-b0d1b3516d4a
-- title:
--   Erdős 273 reciprocal certificate, part 08
-- statement:
--   In the reciprocal-sum certificate for Erdős problem 273, take the exponents of the primes $2,3,5,7,11,13,17,19,23$ in the half-period. A prefix specifies the exponents of the first one to four primes in that order. The certificate returns true on every branch with one of the following prefixes.
--
--   $(4, 3)$, $(4, 4)$, $(4, 5)$, $(4, 6)$, $(4, 7)$, $(4, 8)$, $(4, 9)$, $(4, 10)$, $(4, 11)$.
--
--   The checks supply the corresponding cases of the finite certificate for the reciprocal bound below eight million.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
open Erdos273

theorem Erdos273.reciprocal_prefixes_08 :
    (pairCertificatePublic 4 3 = true) ∧
    (pairCertificatePublic 4 4 = true) ∧
    (pairCertificatePublic 4 5 = true) ∧
    (pairCertificatePublic 4 6 = true) ∧
    (pairCertificatePublic 4 7 = true) ∧
    (pairCertificatePublic 4 8 = true) ∧
    (pairCertificatePublic 4 9 = true) ∧
    (pairCertificatePublic 4 10 = true) ∧
    (pairCertificatePublic 4 11 = true) := by sorry
