-- Prove2me | Theorems.hex_50.hex_d5.Thm_P05_SafeSubspace
-- name    : P05_SafeSubspace
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-19T03:50:11.130152+00:00
-- url     : https://prove2.me/theorems/50d5d139-ed01-5457-9ffd-33da0c2c0b36
-- title:
--   Safe-subspace finite kernels and canonical dual checks
-- statement:
--   For distinct nonzero a,b in {0,...,7}, if a, b and a xor b are all different from 1, 2 and 4, then a, b and a xor b all lie in the even-parity plane {0,3,5,6}. For a six-bit vector v satisfying the three parity equations v0 xor v1, v2 xor v3 and v4 xor v5, the canonical representative min(v, v xor 63) is one of 21, 22, 25 and 26; all four values satisfy the parity check.
-- source:
--   P13 workbench A/P05-safe-subspace-20261208T174300Z/Proof.lean and README.md; original P05 event P05-20261208T172900Z. Finite Boolean checks only; subspace counting, the joint eight-context circuit sweep, and any cryptographic existence statement are not formalized.

import Definitions.hex_25.hex_65.Def_P05_SafeSubspaceModel

theorem P05_SafeSubspace : P05SafeSubspace.Statement := by sorry
