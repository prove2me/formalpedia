-- Prove2me | Theorems.hex_d3.hex_8d.Thm_Noncomputability_Advances_root_limit
-- name    : Noncomputability.Advances.root_limit
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:20:09.178925+00:00
-- url     : https://prove2.me/theorems/d38d95b9-406a-56ef-8dc0-d6c5c92c4602
-- title:
--   The exponential base is the limit of the overlap roots
-- statement:
--   Fix a finite-dimensional channel $N$ and a Stinespring isometry $V$ with range projection $\Pi=VV^*$. For $R\ge0$ and $n\ge1$ let $\omega_n(R)$ be the largest squared norm of $\Pi^{\otimes n}\phi$ over unit vectors $\phi$ of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across all output registers versus all environment registers.
--
--   The overlap roots converge and satisfy
--
--   $$
--   \lim_{n\to\infty}\omega_n(R)^{1/n}
--   =\sup_{n\ge1}\omega_n(R)^{1/n}=\Lambda(R).
--   $$
--
--   Thus an eventual geometric bound controls the least base valid at every positive length.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, lines 1937–1954.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances
open Filter Topology

theorem Noncomputability.Advances.root_limit (T : Channel) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (rootOverlap T R) atTop (𝓝 (Lambda T R)) := by sorry
