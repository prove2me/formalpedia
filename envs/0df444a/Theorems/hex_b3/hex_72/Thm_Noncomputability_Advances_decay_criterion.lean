-- Prove2me | Theorems.hex_b3.hex_72.Thm_Noncomputability_Advances_decay_criterion
-- name    : Noncomputability.Advances.decay_criterion
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:13:34.517697+00:00
-- url     : https://prove2.me/theorems/b372f874-f849-5c9a-aaa8-2d5c94091299
-- title:
--   The entropy threshold for exponential decay at every blocklength
-- statement:
--   Fix a finite-dimensional channel $N$ and a Stinespring isometry $V$ with range projection $\Pi=VV^*$. For $R\ge0$ and $n\ge1$ let $\omega_n(R)$ be the largest squared norm of $\Pi^{\otimes n}\phi$ over unit vectors $\phi$ of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across all output registers versus all environment registers. Write $\Lambda(R)=\sup_{n\ge1}\omega_n(R)^{1/n}$. Let $h$ be the infimum over positive blocklengths of the minimum output entropy per use, in bits.
--
--   Then
--
--   $$
--   \begin{aligned}
--   R<h
--   &\iff \Lambda(R)<1\\
--   &\iff \exists b\in\mathbb Q\cap(0,1)\
--   \forall n\ge1,\quad\omega_n(R)\le b^n.
--   \end{aligned}
--   $$
--
--   A single rational factor controls every positive length. At the boundary $R=h$ the base equals one. This boundary statement concerns only the exponential rate.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Proposition 6, equation (23), lines 1926–1978 and 1989–2083.

import Definitions.hex_aa.hex_8a.Def_NCOverlap
open Noncomputability Noncomputability.Advances
open Nonadditivity

theorem Noncomputability.Advances.decay_criterion (T : Channel) (R : ℝ) (hR : 0 ≤ R) :
    (R < T.hInf ↔ Lambda T R < 1) ∧ (Lambda T R < 1 ↔ RationalDecay T R) := by sorry
