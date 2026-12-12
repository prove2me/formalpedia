-- Prove2me | Theorems.hex_c0.hex_df.Thm_syracuse_affine_block_diversity
-- name    : syracuse_affine_block_diversity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T08:24:48.48293+00:00
-- url     : https://prove2.me/theorems/c0df0595-91d6-5c57-98fc-cabdd568c12b
-- title:
--   Long runs of distinct positive states require many affine block maps at a common scale
-- statement:
--   Fix nonnegative integers $d,h$. There is $N>0$ such that, for every integer $g\ge N$, any $N+1$ pairwise distinct positive integers $X_i\le 2^{(h+i)g}$ satisfying $2^{u_i}X_{i+1}=3^gX_i+M_i$ for $0\le i<N$, with nonnegative integral $u_i$ and positive integral $M_i$, use more than $d$ distinct pairs $(u_i,M_i)$. The bound is independent of the order of the maps and of their individual parameters. The run may be open.
-- source:
--   A local extension of the affine block method in https://prove2.me/theorems/e419507b-2182-5284-a3e6-52c21b2647ff for the Collatz campaign. The arithmetic input is https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Mathlib

set_option autoImplicit false

theorem syracuse_affine_block_diversity :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ g : ℕ, N ≤ g → ∀ x u M : ℕ → ℕ,
        (∀ i, i ≤ N → 0 < x i) →
        (∀ i, i ≤ N → x i ≤ 2 ^ ((h+i)*g)) →
        (∀ i, i < N → 0 < M i) →
        (∀ i, i < N → 2 ^ u i * x (i+1) = 3 ^ g * x i + M i) →
        (∀ i j, i < j → j ≤ N → x i ≠ x j) →
          d < ((Finset.range N).image fun i => (u i,M i)).card := by sorry
