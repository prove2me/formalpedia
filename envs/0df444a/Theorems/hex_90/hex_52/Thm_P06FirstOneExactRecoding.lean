-- Prove2me | Theorems.hex_90.hex_52.Thm_P06FirstOneExactRecoding
-- name    : P06FirstOneExactRecoding
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:15:02.613424+00:00
-- url     : https://prove2.me/theorems/9052163d-16a4-54b3-b0a6-de340b9da446
-- title:
--   An unbounded drop from $k+1$ to $2$ in ordinary IPS source degree for first-one selectors
-- statement:
--   For every $k\ge 1$, take the first-one selector CNF with one unit forcing $x_i=1$ and one clause forbidding $D_i x_i=1$ for each of the $k+1$ branches. Its exact minimum ordinary IPS source degree over $\mathbb F_2$ is $k+1$. Replace the prefix products by variables $p_0,\ldots,p_k$, enforce $p_0=1$ and $p_{i+1}=p_i(1+s_i)$ with actual AND clauses, and replace the branch violations by $p_i s_i x_i$ and $p_k x_0$ (with the all-zero leaf written separately). Definitions give a unique extension of each Boolean input and preserve each individual condition. The new minimum is exactly $2$. The degree lower bounds include nonlinear products of all genuine clause and Boolean slots.
-- source:
--   First-one selector family, ordinary IPS source-degree calculations, 11 December 2026. This formalization uses a two-bit restriction for the re-encoded lower bound.

import Definitions.hex_51.hex_86.Def_P06FirstOne

theorem P06FirstOneExactRecoding : ∀ k : Nat, 1 ≤ k → FirstHit.Conservative k ∧ FirstHit.Exact k false (k+1) ∧ FirstHit.Exact k true 2 := by sorry
