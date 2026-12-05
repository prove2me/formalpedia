-- Prove2me | Theorems.hex_57.hex_48.Thm_GalazkaWdowicka2026_counting
-- name    : GalazkaWdowicka2026.counting
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:53:51.390488+00:00
-- url     : https://prove2.me/theorems/5748b6d4-c2c6-56d4-a0f4-6c6ad3858314
-- title:
--   Proposition 5.3: the parsimonious count behind #P-hardness
-- statement:
--   For every finite simple graph $Q$, let $H$ be $Q$ with two new leaves at each vertex, with $r_v=d_Q(v)+1$ on $V(Q)$ and $r_v=1$ at each new leaf. Then the number of minimum certified dominating sets of $G(H,\mathbf r)$ equals the number of independent sets of $Q$. (The complexity claims are not part of this statement; the count holds for every $Q$, bipartite or not.)
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 5, proof of Proposition 5.3

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

open Classical in
theorem counting {V : Type*} [Fintype V] [DecidableEq V] (Q : SimpleGraph V)
    [DecidableRel Q.Adj] :
    minCertCount (corona (leafExt Q) (leafExtR Q)) =
      (univ.filter (fun S : Finset V => Q.IsIndepSet (S : Set V))).card := by sorry

end GalazkaWdowicka2026
