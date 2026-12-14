-- Prove2me | Theorems.hex_9a.hex_0f.Thm_CapacityPositivity_results
-- name    : CapacityPositivity.results
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T16:39:11.796642+00:00
-- url     : https://prove2.me/theorems/9a0f8434-366d-55cc-944e-f126ca0bbdf5
-- title:
--   Undecidability of positive quantum capacity
-- statement:
--   Let $Q$ and $P$ denote the quantum and private classical capacities of a finite-dimensional memoryless channel. The input consists of its dimensions and the exact real rational entries of its unnormalized Choi matrix. Write $q_k$ and $p_k$ for the optimized coherent and private information per use over $k$ uses, measured in bits.
--
--   **Positivity.** A single computable map takes a program $c$ to a valid channel description $s_c$ satisfying
--
--   $$
--   \begin{aligned}
--   c\text{ halts on empty input} &\implies P\ge Q>0,\\
--   c\text{ never halts} &\implies P=Q=0.
--   \end{aligned}
--   $$
--
--   Both positivity problems are complete for the computably enumerable sets under many-one reductions. Neither is decidable.
--
--   **Delay.** Fix any total computable positive cutoff $\ell$ on descriptions and any rational $\varepsilon>0$. The same reduction can be chosen so that $P\le\varepsilon$ and $p_k=q_k=0$ for every $1\le k\le\ell(s_c)$. Both tests remain undecidable under this promise.
--
--   **Thresholds.** For every rational $r\ge 0$, the strict tests $Q>r$ and $P>r$ are also computably enumerable complete. Even the test $Q>r$ remains undecidable on the following restricted inputs. Both finite rates equal $r$ through the cutoff, $P\le r+\varepsilon$, and either $P=Q=r$ or $P\ge Q>r$.
--
--   Consequently no computable cutoff based on the full channel description suffices to detect the first positive rate.
--
--   **Formalization Note**
--
--   The capacities are defined by the regularized information formulas $Q=\sup_{k\ge1}q_k$ and $P=\sup_{k\ge1}p_k$. Lean index $n$ represents $k=n+1$ channel uses. Algorithms are required to work only on valid descriptions satisfying the stated promise.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11).

import Definitions.hex_c4.hex_70.Def_QPCProblem
open CapacityPositivity

theorem CapacityPositivity.results : PositivityStatement ∧ DelayStatement ∧ ThresholdStatement := by sorry
