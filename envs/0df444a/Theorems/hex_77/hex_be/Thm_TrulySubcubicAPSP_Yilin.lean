-- Prove2me | Theorems.hex_77.hex_be.Thm_TrulySubcubicAPSP_Yilin
-- name    : TrulySubcubicAPSP.Yilin
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:36:28.133015+00:00
-- url     : https://prove2.me/theorems/77bee546-6fa1-58e6-b24e-61ca2d4bf30f
-- title:
--   APSP in $O(n^{2.991627})$ word-RAM steps
-- statement:
--   For every fixed $\kappa\in\mathbb N$, there exist one finite deterministic word-RAM program $P$, one natural constant $b$, and one step-bound function $T$ that work for every input size $n$, including $n=0,1$, and for every word width $W\ge b(\operatorname{Nat.log2}(n)+1)$. All encoded input numbers have absolute value at most $n^\kappa$. The run must halt with the specified verdict and output within $T(n)$ steps.
--
--   For a directed $n$-vertex graph with integer weights and no negative-weight closed walk, accept and compute every exact shortest-path distance in
--   $$T(n)=O(n^{2.991627}).$$
--   Each ordered vertex pair receives a flag and a distance. Reachable pairs have flag one and an attained minimum path weight; unreachable pairs have flag zero and an unconstrained distance slot. Negative edge weights and missing edges are permitted. Empty paths give diagonal distance zero. No assumptions about other algorithms appear in the theorem.
--
--   Establish this bound using the shared APSP and word-RAM definitions of the foundation mission.
-- source:
--   https://github.com/icekylinx/math-research/blob/f9dfaa55d8380f5b2b8a6fabb8e3eb9a32f31ae1/preprints/min-plus-matrix-multiplication/v1/source/main.tex, Theorem thm:main and the following Corollary [All-pairs shortest paths], deterministic O(n^2.991627) min-plus product and APSP for real inputs without negative cycles; integer word-RAM restriction is the formalization target. Hexagon 2611.01425v1.

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Yilin :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.991627 := by sorry
