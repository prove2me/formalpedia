-- Prove2me | Theorems.hex_6c.hex_0f.Thm_Noncomputability_noncomputability
-- name    : Noncomputability.noncomputability
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:07:20.083311+00:00
-- url     : https://prove2.me/theorems/6c0fadd3-a914-51af-8515-722d9ba90b5a
-- title:
--   Noncomputability of quantum, private and classical capacities
-- statement:
--   A finite-dimensional memoryless quantum channel $N$ is given by its input and output dimensions and the exact real rational entries of its unnormalized Choi matrix. Let $d$ be the larger dimension. For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$. Write $h_\infty$ for the infimum over $n$ of the minimum output entropy per use.
--
--   Fix any nonnegative computable error function $e$ satisfying $e(d)=o(\log d)$. For each quantity separately,
--
--   $$
--   F\in\{Q,P,C,h_\infty\},
--   $$
--
--   there is no algorithm that halts on every such channel description and returns a rational $x$ satisfying
--
--   $$
--   |x-F(N)|\le e(d).
--   $$
--
--   Even an error that grows without bound can be too small for a uniform algorithm. The impossibility applies to each individual estimation problem.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1, first assertion, lines 102–157. See also lines 527–533 and 1845–1872.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability
open Asymptotics Filter

theorem Noncomputability.noncomputability (e : ℕ → ℝ) (hn : ∀ d, 0 ≤ e d)
    (hc : Effective e) (ho : e =o[atTop] logScale) :
    ¬Estimable Channel.Q e AllChannels ∧
    ¬Estimable Channel.P e AllChannels ∧
    ¬Estimable Channel.C e AllChannels ∧
    ¬Estimable Channel.hInf e AllChannels := by sorry
