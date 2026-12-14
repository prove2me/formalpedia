-- Prove2me | Theorems.hex_89.hex_c7.Thm_TrulySubcubicAPSP_Yilin2
-- name    : TrulySubcubicAPSP.Yilin2
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T02:35:54.381582+00:00
-- url     : https://prove2.me/theorems/89c70c78-b6bd-5b43-8e79-e1fe89a6e84a
-- title:
--   APSP in $O(n^{2.8543})$ word-RAM steps
-- statement:
--   For every fixed $\kappa\in\mathbb N$, there exist one finite deterministic word-RAM program $P$, one natural constant $b$, and one step-bound function $T$ that work for every input size $n$, including $n=0,1$, and for every word width $W\ge b(\operatorname{Nat.log2}(n)+1)$. All encoded input numbers have absolute value at most $n^\kappa$. The run must halt with the specified verdict and output within $T(n)$ steps.
--
--   For a directed $n$-vertex graph with integer weights and no negative-weight closed walk, accept and compute every exact shortest-path distance in
--   $$T(n)=O(n^{2.8543}).$$
--   Each ordered vertex pair receives a flag and a distance. Reachable pairs have flag one and an attained minimum path weight; unreachable pairs have flag zero and an unconstrained distance slot. Negative edge weights and missing edges are permitted. Empty paths give diagonal distance zero. No assumptions about other algorithms appear in the theorem.
--
--   Establish this bound using the shared APSP and word-RAM definitions of the foundation mission.
-- source:
--   https://github.com/icekylinx/math-research/blob/main/preprints/min-plus-sparse-modular-listing/v1/source/main.tex, Corollary m:apsp (integer word-RAM bound), Theorem m:main with witness; deterministic O(n^2.8543) for polynomially bounded integers, derived at rate sigma=2.85429 (Theorem m:listing, single chart). Hexagon 2612.01673v1.

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Yilin2 :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.8543 := by sorry
