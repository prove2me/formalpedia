-- Prove2me | Theorems.hex_c7.hex_13.Thm_Noncomputability_Advances_Strong_no_exponent_estimator
-- name    : Noncomputability.Advances.Strong.no_exponent_estimator
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:12:36.44866+00:00
-- url     : https://prove2.me/theorems/c7134a06-6046-58fb-b1e1-46237ff2af95
-- title:
--   Noncomputability of the classical strong converse exponent above capacity
-- statement:
--   For a finite-dimensional memoryless channel $M$ and a rate $r$ in bits per use, let $s_n(M,r)$ be the optimal average decoding success for $\lceil2^{nr}\rceil$ equiprobable messages. The encoder may use arbitrary joint states on the $n$ inputs. The decoder may use any positive measurement summing to the identity. Define the classical strong converse exponent, when the limit exists, by
--
--   $$
--   E(M,r)=\lim_{n\to\infty}-\frac1n\log_2 s_n(M,r).
--   $$
--
--   For each fixed real $\varepsilon>0$, no algorithm given the dimensions, a real rational unnormalized Choi matrix of $M$ and a rational $r$ always halts and returns a rational $x$ with
--
--   $$
--   |x-E(M,r)|\le\varepsilon
--   $$
--
--   on inputs where $r>C(M)$ and the limit exists. Here $C$ is the classical capacity defined by regularized Holevo information.
--
--   The obstruction persists even if the algorithm has no obligations at or below capacity or where the limit fails to exist.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Corollary 8, lines 2273–2366.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong

theorem Noncomputability.Advances.Strong.no_exponent_estimator (ε : ℝ) (he : 0 < ε) : ¬ EstimatesExponent ε := by sorry
