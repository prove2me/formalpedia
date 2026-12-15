-- Prove2me | Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
-- name    : Noncomputability.hard_tests
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:07:37.909488+00:00
-- url     : https://prove2.me/theorems/57891756-de72-5068-84dd-f1625ab080af
-- title:
--   Finite permutation tests with value one exactly for halting programs
-- statement:
--   A permutation test $T$ specifies finitely many generators, words in those generators and their inverses, and a rational acceptance table. For an assignment of permutations on $n$ points, evaluate all words at the same uniform point. The table is indexed by the bits recording which words fix that point. Let $A_n(T)$ be the largest mean acceptance probability over all assignments.
--
--   A total algorithm takes each program code $c$ to such a test $T_c$ with
--
--   $$
--   c\text{ halts on input }0
--   \quad\Longleftrightarrow\quad
--   \sup_{n\ge 1} A_n(T_c)=1.
--   $$
--
--   The finite action size $n$ becomes the blocklength in the channel construction. No computable lower bound on the deficit from one is required.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section III, lines 535–554.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.hard_tests : HardTests := by sorry
