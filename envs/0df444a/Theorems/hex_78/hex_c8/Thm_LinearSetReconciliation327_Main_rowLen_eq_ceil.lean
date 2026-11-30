-- Prove2me | Theorems.hex_78.hex_c8.Thm_LinearSetReconciliation327_Main_rowLen_eq_ceil
-- name    : LinearSetReconciliation327.Main.rowLen_eq_ceil
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:44:03.758389+00:00
-- url     : https://prove2.me/theorems/78c896ad-eb5b-58fc-9817-d129135ed48c
-- title:
--   Row lengths of the cyclic row partition: $N_j=\lceil (n-j)/d\rceil$
-- statement:
--   In the top layer the $n$ (permuted) coordinates are dealt cyclically to $d$ rows: position $p\in[n]$ goes to row $p \bmod d$ at local index $\lfloor p/d\rfloor$. Let $N_j$ be the number of positions dealt to row $j$.
--
--   **Theorem.** For every row $j<d$,
--
--   $$N_j=\Big\lfloor\frac{n+d-1-j}{d}\Big\rfloor=\Big\lceil\frac{n-j}{d}\Big\rceil,$$
--
--   and for every $v\in\mathbb N$,
--
--   $$v<N_j\iff vd+j<n .$$
--
--   So the local positions of row $j$ are exactly $[N_j]=\{0,\dots,N_j-1\}$, and local position $v$ of row $j$ is the coordinate $vd+j$. In particular every row has at most $N=\lceil n/d\rceil$ positions, and the row decoders' candidate sets $S\subseteq[N_j]$ translate back to coordinates $vd+j<n$.
--
--   **Formalization Note** `rowLen n d j` is defined as the number of $p<n$ with $p \bmod d=j$.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy (mission #327 resource), Section 3.2 / Section 6.2: the n coordinates are dealt to m = d rows; row j has the local positions [N_j], with N = ceil(n/d).

import Mathlib
import Definitions.hex_2a.hex_e9.Def_LinearSetReconciliation327_Main_Basic

open Finset

theorem LinearSetReconciliation327.Main.rowLen_eq_ceil (n d j : ℕ) (hj : j < d) :
    LinearSetReconciliation327.Main.rowLen n d j = (n + d - 1 - j) / d ∧
      (∀ v, v < LinearSetReconciliation327.Main.rowLen n d j ↔ v * d + j < n) := by sorry
