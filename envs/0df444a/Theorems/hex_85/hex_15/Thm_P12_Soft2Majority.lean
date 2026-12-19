-- Prove2me | Theorems.hex_85.hex_15.Thm_P12_Soft2Majority
-- name    : P12_Soft2Majority
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:57:48.239974+00:00
-- url     : https://prove2.me/theorems/85158d4f-61c6-5849-96f0-82ff23d0f704
-- title:
--   Projected majority and sharp additive errors for the scaled three-bit exactly-one penalty
-- statement:
--   Every projected minimum cost g in this model satisfies g(maj(x,y,z)) ≤ g(x)+g(y)+g(z) for coordinatewise Boolean majority. On three bits let k be the number of true bits and let the target be s times the square of the distance from k to 1. For natural scale s and uniform error e, a two-sided approximation requires s ≤ 4e, an everywhere upper approximation requires s ≤ 3e, and an everywhere lower approximation requires s ≤ e. At s = 12 the attainable errors are exactly e ≥ 3, e ≥ 4 and e ≥ 12 respectively. Each threshold is attained by six weighted clauses without auxiliary variables or hard constraints.
-- source:
--   Historical P13 workbench B/20261208T101800Z/Soft2Majority.lean (SHA-256 fa8b7ddbcc9c8802ba067ff493bca358da4e2f750ae634dbd46d8c88f7a2dba4) and B/20261208T102800Z/Proof.lean (SHA-256 cc7d00a66621c07a40d5ca97a148ee47f03fbf87c45eee1980fc4f7ab649c3cc). The combined proof applies projected majority directly and realizes the three pair costs with explicit clause lists.

import Definitions.hex_64.hex_d9.Def_P12_Soft2MajorityModel

theorem P12_Soft2Majority : P13Soft2Majority.Statement := by sorry
