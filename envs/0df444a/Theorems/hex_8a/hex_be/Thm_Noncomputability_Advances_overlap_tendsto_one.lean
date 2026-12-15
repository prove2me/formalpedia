-- Prove2me | Theorems.hex_8a.hex_be.Thm_Noncomputability_Advances_overlap_tendsto_one
-- name    : Noncomputability.Advances.overlap_tendsto_one
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:21:13.34666+00:00
-- url     : https://prove2.me/theorems/8abee58d-40e4-5ce8-b8d8-d18eb299f264
-- title:
--   Above the entropy threshold the overlaps converge to one
-- statement:
--   Fix a finite-dimensional channel $N$ and a Stinespring isometry $V$ with range projection $\Pi=VV^*$. For $R\ge0$ and $n\ge1$ let $\omega_n(R)$ be the largest squared norm of $\Pi^{\otimes n}\phi$ over unit vectors $\phi$ of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across all output registers versus all environment registers. Let $h$ be the infimum over positive blocklengths of the minimum output entropy per use, in bits.
--
--   For every real rate strictly above that threshold,
--
--   $$
--   R>h\quad\Longrightarrow\quad\lim_{n\to\infty}\omega_n(R)=1.
--   $$
--
--   The conclusion controls the overlaps themselves at every sufficiently large length. It imposes no condition on their convergence at $R=h$.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, lines 2081–2083 and 2119–2125.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
open Noncomputability Noncomputability.Advances
open Filter Topology

theorem Noncomputability.Advances.overlap_tendsto_one (T : Channel) (R : ℝ) (hR : T.hInf < R) :
    Tendsto (overlap T R) atTop (𝓝 1) := by sorry
