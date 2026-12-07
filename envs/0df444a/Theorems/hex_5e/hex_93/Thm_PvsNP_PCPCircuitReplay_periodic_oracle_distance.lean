-- Prove2me | Theorems.hex_5e.hex_93.Thm_PvsNP_PCPCircuitReplay_periodic_oracle_distance
-- name    : PvsNP.PCPCircuitReplay.periodic_oracle_distance
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T09:21:15.648973+00:00
-- url     : https://prove2.me/theorems/5e93fa25-3d15-5b2f-86cf-d5d340d6667a
-- title:
--   A blockwise disagreement lower bound gives the same relative distance from a repeated binary word
-- statement:
--   Let $f:I\to\{0,1\}$ be a target block, and let $g:B\times I\to\{0,1\}$ be another word on a finite set $B$ of blocks, each indexed by the same finite set $I$. If in each block the disagreement count with $f$ multiplied by the natural number $q$ is at least $|I|$, then the total disagreement count with the repeated word, multiplied by $q$, is at least $|B|\,|I|$. Thus if the total relative distance is strictly below $1/q$, at least one block also has distance strictly below $1/q$.
-- source:
--   Disjoint decomposition of the disagreement set by block. This is used to test systematic proof-oracle representations of native halting computations.

import Mathlib

set_option autoImplicit false

theorem PvsNP.PCPCircuitReplay.periodic_oracle_distance {Blocks Positions : Type}
    [Fintype Blocks] [Fintype Positions]
    (target : Positions → Bool) (oracle : Blocks × Positions → Bool) (q : ℕ)
    (each : ∀ b : Blocks,
      Fintype.card Positions ≤ q * Fintype.card {i : Positions // oracle (b,i) ≠ target i}) :
    Fintype.card Blocks * Fintype.card Positions ≤
      q * Fintype.card {p : Blocks × Positions // oracle p ≠ target p.2} := by sorry
