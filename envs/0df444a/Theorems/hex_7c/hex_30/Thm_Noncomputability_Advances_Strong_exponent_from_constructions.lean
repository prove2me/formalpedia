-- Prove2me | Theorems.hex_7c.hex_30.Thm_Noncomputability_Advances_Strong_exponent_from_constructions
-- name    : Noncomputability.Advances.Strong.exponent_from_constructions
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:20.403537+00:00
-- url     : https://prove2.me/theorems/7c302c59-3704-527d-8cdc-5c6d9803b546
-- title:
--   The exponent obstruction from permutation tests and their entropy simulation
-- statement:
--   Assume two uniform constructions. First, a program is mapped computably to a finite permutation test whose value is one exactly when the program halts on zero. Second, a computably described family of such tests has a computable real rational channel simulation. Its minimum output entropy per use tracks the rejection probability times a growing scale, up to a baseline approximable within one bit and bounded errors uniform in the blocklength. The upper estimate is available at every stage and the converse for every sufficiently large stage of each test.
--
--   **Conclusion**
--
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
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Corollary 8, lines 2273–2366. This is the reduction with the construction hypotheses explicit.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong

theorem Noncomputability.Advances.Strong.exponent_from_constructions (tests : HardTests) (entropy : EntropyConstruction)
    (ε : ℝ) (he : 0 < ε) : ¬ EstimatesExponent ε := by sorry
