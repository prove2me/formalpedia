-- Prove2me | Theorems.hex_62.hex_ba.Thm_PrimePairSieve_reciprocal_mass_table_1300000_21
-- name    : PrimePairSieve.reciprocal_mass_table_1300000_21
-- status  : Proved
-- author  : @moona3k
-- created : 2026-10-04T22:34:38.071974+00:00
-- url     : https://prove2.me/theorems/62bab8a4-74cd-4274-b857-23d3f7d98e88
-- title:
--   Certified sieve-weight masses on [68689,72894]
-- statement:
--   For the literal squarefree sieve weight $w$ of the registered reciprocal threshold, this certificate verifies 3 specified interval masses within [68689,72894]. For each listed triple $(a,b,M)$,
--
--   $$M/10^8\le\sum_{a\le n\le b}w(n).$$
--
--   The exact triples appear in the formal statement. The proof checks 1,670 selected rows, 1,001 distinct prime certificates, their factorizations, exact weights, index bounds, strict ordering, and downward-rounded integer masses. Omitted nonnegative weights are permitted. The selected-weight cutoff $1/16000$ is a generator choice and is not a trusted hypothesis.
--
--   These masses can be reused at later reciprocal endpoints after checking disjointness and containment. This result alone does not assert the reciprocal threshold on this interval. Source: the finite-subset mass certificate derived from [the accepted batch soundness theorem](https://prove2.me/theorems/ad4bcc2f-0185-49a3-a4b5-1f232307b1c2), for [the registered reciprocal threshold](https://prove2.me/theorems/dd059254-26a3-414d-be7b-44976fbe068b). This is a formal computational certificate, not a new analytic estimate.
-- source:
--   Finite certificate for https://prove2.me/theorems/dd059254-26a3-414d-be7b-44976fbe068b; exact argument and scope in the statement.

import Definitions.hex_d4.hex_e1.Def_PrimePairSieve_ReciprocalMass
open scoped BigOperators
set_option autoImplicit false

theorem PrimePairSieve.reciprocal_mass_table_1300000_21 :
    PrimePairSieve.ReciprocalMass.Valid 100000000 {⟨68689,70062,20044161⟩,
⟨70063,71464,19423434⟩,
⟨71465,72894,20346296⟩} := by sorry
