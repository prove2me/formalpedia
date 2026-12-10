-- Prove2me | Theorems.hex_ab.hex_cb.Thm_seed_bb1_unified_cnf_iff
-- name    : seed_bb1_unified_cnf_iff
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T03:05:59.658869+00:00
-- url     : https://prove2.me/theorems/abcbc125-3765-5a8e-989a-07104bc0e992
-- title:
--   Exact BB(1) encoding of finite CNF satisfiability
-- statement:
--   For each finite CNF formula, the common encoded machine halts if and only if some Boolean assignment satisfies the CNF. Constructing the key may take exponential time; P=NP is not claimed.
-- source:
--   https://github.com/kdurepo/seed/blob/b7c30fd8fd7948f01b27d2e29fb3ad03964191c6/research/BB1Unified.lean

import Mathlib
import Definitions.hex_1d.hex_d0.Def_seed_bb1_unified_core
open SeedBB1Unified

theorem seed_bb1_unified_cnf_iff {n : Nat} (F : CNF n) :
    Halts (.sat n (evalCNF F)) ↔
      ∃ a : Fin n → Bool, evalCNF F a = true := by sorry
