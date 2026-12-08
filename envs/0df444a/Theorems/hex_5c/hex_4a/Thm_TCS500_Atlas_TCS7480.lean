-- Prove2me | Theorems.hex_5c.hex_4a.Thm_TCS500_Atlas_TCS7480
-- name    : TCS500.Atlas.TCS7480
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:18.4657+00:00
-- url     : https://prove2.me/theorems/5c4a252c-659e-5212-96fa-19fcb0d1c2b7
-- title:
--   Stationary-start cover-time lower bound (TCS-7480)
-- statement:
--   For every finite irreducible reversible discrete-time Markov chain on $n\ge2$ states started in stationarity, does its cover time $C$ satisfy
--
--   $$
--   \mathbb E_\pi[C]\ge(n-1)\sum_{j=1}^{n-1}\frac1j\,?
--   $$
--
--   The transition matrix $P$ has nonnegative real entries and each row sums to one. Irreducibility means that for every $i,j$ there is $t\ge0$ with $(P^t)_{ij}>0$. Its unique stationary distribution $\pi$ has positive entries and satisfies $\pi P=\pi$. Reversibility requires $\pi_i P_{ij}=\pi_j P_{ji}$. Self-loops and periodic chains are allowed.
--
--   Draw $X_0\sim\pi$ and evolve using $P$. The cover time $C=\min\{t\ge0:\{X_0,\ldots,X_t\}=\{1,\ldots,n\}\}$ counts transitions. The initial state counts as visited at time zero, and the expectation includes the choice of $X_0$. The bound is required at each finite $n$.
--
--   Give a complete Lean-checked proof of the stated proposition or its negation for the specified model.
-- source:
--   TCS-7480, Stationary-start cover-time lower bound, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7480. David Aldous; James Allen Fill Reversible Markov Chains and Random Walks on Graphs, Section 6.6.4, Open Problem 6.30 and Theorem 6.31. https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S6.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Chains.lean (Atlas500.GroupC.TCS7480).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS7480 :
    Atlas500.GroupC.TCS7480 := by sorry
