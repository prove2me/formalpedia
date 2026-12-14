-- Prove2me | Theorems.hex_68.hex_c7.Thm_TCS7167BinaryISIS_candidate_fp
-- name    : TCS7167BinaryISIS.candidate_fp
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:03:28.013203+00:00
-- url     : https://prove2.me/theorems/68c71972-c5bf-5fd0-a82f-da371bb2f7c9
-- title:
--   Ajtai's binary knapsack word function is in Atlas FP
-- statement:
--   The binary ISIS candidate (tagged output of the matrix and $Ax \bmod q$, one block per row) is in Atlas FP: a single deterministic multi-tape TM computes it on every word within one polynomial time bound.
--
--   Each output block is exactly a modular subset-sum instance: the $m$ entries of row $i$ (each $\log_2 q$ bits) followed by $\sum_{l : x_l = 1} A_{il} \bmod q$. So the TCS7167 subset-sum evaluator infrastructure (bit-stack compiler, length prefix, carry-pass adder) is expected to apply row by row.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, pp. 99-108 (ECCC TR96-007), the function A x mod q on 0/1 vectors; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (inhomogeneous SIS). Instantiated with n = 2^j, q = 2^(4j), m = 8j 2^j. Target: TCS-7167, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS

theorem TCS7167BinaryISIS.candidate_fp : Atlas500.B.FP TCS7167BinaryISIS.candidate := by sorry
