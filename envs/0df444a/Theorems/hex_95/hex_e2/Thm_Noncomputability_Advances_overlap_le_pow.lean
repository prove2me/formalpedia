-- Prove2me | Theorems.hex_95.hex_e2.Thm_Noncomputability_Advances_overlap_le_pow
-- name    : Noncomputability.Advances.overlap_le_pow
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:20:09.461744+00:00
-- url     : https://prove2.me/theorems/95e2a03d-37be-5817-8482-6733a967aee8
-- title:
--   The least exponential base controls every finite overlap
-- statement:
--   Let $N$ be a finite-dimensional channel. Fix a real $R$ and an integer $n\ge1$, and put $K_n=2^{\max(0,\lfloor nR\rfloor)}$. For each positive length $j$ define $\omega_j(R)$ as the supremum over pure inputs of the total mass of the leading $K_j$ output eigenvalues of $N^{\otimes j}$, padding by zeros. Write $\Lambda(R)=\sup_{n\ge1}\omega_n(R)^{1/n}$.
--
--   At every positive length,
--
--   $$
--   \omega_n(R)\le\Lambda(R)^n.
--   $$
--
--   There is no multiplicative prefactor or minimum starting length in this bound.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, lines 1939–1954.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances
open Filter Topology

theorem Noncomputability.Advances.overlap_le_pow (T : Channel) (R : ℝ) (n : ℕ) :
    overlap T R n ≤ (Lambda T R)^(n+1) := by sorry
