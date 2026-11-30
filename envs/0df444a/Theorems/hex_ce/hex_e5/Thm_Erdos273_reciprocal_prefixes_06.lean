-- Prove2me | Theorems.hex_ce.hex_e5.Thm_Erdos273_reciprocal_prefixes_06
-- name    : Erdos273.reciprocal_prefixes_06
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:07:33.39811+00:00
-- url     : https://prove2.me/theorems/cee5721b-7041-4960-9c9b-875515e0b972
-- title:
--   Erdős 273 reciprocal certificate, part 06
-- statement:
--   In the reciprocal-sum certificate for Erdős problem 273, take the exponents of the primes $2,3,5,7,11,13,17,19,23$ in the half-period. A prefix specifies the exponents of the first one to four primes in that order. The certificate returns true on every branch with one of the following prefixes.
--
--   $(3, 4)$, $(3, 5)$, $(3, 6)$, $(3, 7)$, $(3, 8)$, $(3, 9)$, $(3, 10)$, $(3, 11)$, $(4, 0)$, $(4, 1)$.
--
--   The checks supply the corresponding cases of the finite certificate for the reciprocal bound below eight million.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
open Erdos273

theorem Erdos273.reciprocal_prefixes_06 :
    (pairCertificatePublic 3 4 = true) ∧
    (pairCertificatePublic 3 5 = true) ∧
    (pairCertificatePublic 3 6 = true) ∧
    (pairCertificatePublic 3 7 = true) ∧
    (pairCertificatePublic 3 8 = true) ∧
    (pairCertificatePublic 3 9 = true) ∧
    (pairCertificatePublic 3 10 = true) ∧
    (pairCertificatePublic 3 11 = true) ∧
    (pairCertificatePublic 4 0 = true) ∧
    (pairCertificatePublic 4 1 = true) := by sorry
