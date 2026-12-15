-- Prove2me | Theorems.hex_70.hex_50.Thm_Noncomputability_Advances_no_overlap_separator
-- name    : Noncomputability.Advances.no_overlap_separator
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:12:51.425607+00:00
-- url     : https://prove2.me/theorems/7050813a-4905-533b-877a-f49bbbed1b18
-- title:
--   Exponential decay cannot be separated effectively from overlap tending to one
-- statement:
--   The input consists of a nonzero real rational orthogonal projection $\Pi$ with both bipartite dimensions and a nonnegative rational rate $R$. For $n\ge1$ let $\omega_n(R)$ be the largest squared projection norm onto the range of $\Pi^{\otimes n}$ among unit vectors of Schmidt rank at most $2^{\lfloor nR\rfloor}$ across the two groups of registers. Write $\Lambda(R)$ for the least nonnegative base with $\omega_n(R)\le\Lambda(R)^n$ for every $n\ge1$.
--
--   No computably enumerable acceptance test simultaneously satisfies
--
--   $$
--   \begin{aligned}
--   \Lambda(R)<1 &\ \Longrightarrow\ \text{accept},\\
--   \lim_{n\to\infty}\omega_n(R)=1 &\ \Longrightarrow\ \text{never accept}.
--   \end{aligned}
--   $$
--
--   The test may do anything when neither condition holds. Thus impossibility persists even after dropping the requirement to classify every instance with base one.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, proof of Corollary 7, lines 2119–2125.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.no_overlap_separator : ¬ SeparatesOverlap := by sorry
