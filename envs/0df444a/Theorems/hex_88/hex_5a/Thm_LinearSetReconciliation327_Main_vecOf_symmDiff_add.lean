-- Prove2me | Theorems.hex_88.hex_5a.Thm_LinearSetReconciliation327_Main_vecOf_symmDiff_add
-- name    : LinearSetReconciliation327.Main.vecOf_symmDiff_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:35:41.182381+00:00
-- url     : https://prove2.me/theorems/885a7b0d-e737-52cb-acd4-ded937f34522
-- title:
--   Indicator of a symmetric difference is the $\mathbb F_2$-sum of indicators
-- statement:
--   For a finite set $S\subseteq\mathbb N$ and $N\in\mathbb N$, let $\mathbf 1^{(N)}_S\in\mathbb F_2^N$ denote the indicator vector of $S\cap\{0,\dots,N-1\}$, i.e. $(\mathbf 1^{(N)}_S)_i=1$ if $i\in S$ and $0$ otherwise. Then for all finite $A,B\subseteq\mathbb N$,
--
--   $$
--   \mathbf 1^{(N)}_{A\,\triangle\,B}=\mathbf 1^{(N)}_A+\mathbf 1^{(N)}_B\qquad\text{in }\mathbb F_2^N .
--   $$
--
--   This is the identification of sets with vectors over $\mathbb F_2$ used throughout the paper (Section 1.1 and Section 6): the set difference $x\,\triangle\,\hat x$ is the vector $x+\hat x$, which is why a linear sketch of the residual $x-\hat x$ can be obtained by subtracting the sketch of the decoded part $\hat x$ from the sketch of $x$ (the residual step of the decoder in the proof of Theorem 6.5).
--
--   **Formalization Note** The indicator vector is `LinearSetReconciliation327.Main.Z.vecOf N S : Fin N → ZMod 2` from the definition library `LinearSetReconciliation327_Main_ZR_Base`.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 1.1 (sets as vectors over F_2) and proof of Theorem 6.5 (residual step), PDF p.31

import Mathlib
import Definitions.hex_d1.hex_f8.Def_LinearSetReconciliation327_Main_ZR_Base

open Finset

theorem LinearSetReconciliation327.Main.vecOf_symmDiff_add (N : ℕ) (A B : Finset ℕ) :
    LinearSetReconciliation327.Main.Z.vecOf N (symmDiff A B) =
      LinearSetReconciliation327.Main.Z.vecOf N A + LinearSetReconciliation327.Main.Z.vecOf N B := by sorry
