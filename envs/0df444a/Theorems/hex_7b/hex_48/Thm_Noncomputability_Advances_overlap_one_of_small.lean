-- Prove2me | Theorems.hex_7b.hex_48.Thm_Noncomputability_Advances_overlap_one_of_small
-- name    : Noncomputability.Advances.overlap_one_of_small
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:20:49.391282+00:00
-- url     : https://prove2.me/theorems/7b48acf8-416b-5225-a90b-63e2c487edfb
-- title:
--   Overlap is one when one local dimension is one
-- statement:
--   Fix a finite-dimensional channel $N$ and a Stinespring isometry $V$ with range projection $\Pi=VV^*$. For $R\ge0$ and $n\ge1$ let $\omega_n(R)$ be the largest squared norm of $\Pi^{\otimes n}\phi$ over unit vectors $\phi$ of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across all output registers versus all environment registers.
--
--   If the smaller of the output and environment dimensions is one, then
--
--   $$
--   \omega_n(R)=1\qquad(n\ge1,\ R\ge0).
--   $$
--
--   This treats the degenerate case before introducing a rank cost involving the logarithm of $d_*^2-1$. Here $d_*$ is the smaller dimension.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Proposition 6, lines 1926–1935 and 1979–1982.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.overlap_one_of_small (T : Channel) (R : ℝ) (hR : 0 ≤ R)
    (h : min T.output T.env = 1) (n : ℕ) : overlap T R n = 1 := by sorry
