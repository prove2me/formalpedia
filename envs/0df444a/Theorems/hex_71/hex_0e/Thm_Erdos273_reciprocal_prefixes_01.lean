-- Prove2me | Theorems.hex_71.hex_0e.Thm_Erdos273_reciprocal_prefixes_01
-- name    : Erdos273.reciprocal_prefixes_01
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:07:27.98523+00:00
-- url     : https://prove2.me/theorems/710e80fc-f519-473b-b664-b71bffeaed52
-- title:
--   Erdős 273 reciprocal certificate, part 01
-- statement:
--   In the reciprocal-sum certificate for Erdős problem 273, take the exponents of the primes $2,3,5,7,11,13,17,19,23$ in the half-period. A prefix specifies the exponents of the first one to four primes in that order. The certificate returns true on every branch with one of the following prefixes.
--
--   $(0)$, $(1)$, $(2, 0)$, $(2, 1)$, $(2, 2)$.
--
--   The checks supply the corresponding cases of the finite certificate for the reciprocal bound below eight million.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
open Erdos273

theorem Erdos273.reciprocal_prefixes_01 :
    (∀ f : ℕ, pairCertificatePublic 0 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 1 f = true) ∧
    (pairCertificatePublic 2 0 = true) ∧
    (pairCertificatePublic 2 1 = true) ∧
    (pairCertificatePublic 2 2 = true) := by sorry
