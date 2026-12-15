-- Prove2me | Theorems.hex_b3.hex_3d.Thm_Noncomputability_Advances_quantum_cut
-- name    : Noncomputability.Advances.quantum_cut
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:56.670275+00:00
-- url     : https://prove2.me/theorems/b33d3e87-3fdf-5713-b9bc-8a2b811b0635
-- title:
--   Strict lower bounds on quantum capacity are computably enumerable
-- statement:
--   The input consists of a channel's two dimensions, the exact real rational entries of its unnormalized Choi matrix and a rational threshold $r$. For $n\ge1$, write $q_n$ for the optimized coherent information per use over $n$ copies of the channel $N$, in bits. The quantum capacity is $Q(N)=\sup_{n\ge1}q_n(N)$.
--
--   There is a single algorithm whose acceptance on every valid input is equivalent to
--
--   $$
--   r<Q(N).
--   $$
--
--   Equality is excluded. This search gives one side of the Turing reduction for uniform estimation.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 102–150 and 178–204.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.quantum_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.Q := by sorry
