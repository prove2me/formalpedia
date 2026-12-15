-- Prove2me | Theorems.hex_66.hex_4d.Thm_GalazkaWdowicka2026_flow
-- name    : GalazkaWdowicka2026.flow
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:52:08.800481+00:00
-- url     : https://prove2.me/theorems/664d7a50-a1f8-597d-9ddb-776b0fa45ae0
-- title:
--   Theorem 3.1: on bipartite bases, cer = R + nu_b(H)
-- statement:
--   For every bipartite base $H$ (2-colourable) and all integers $r_v\ge1$, with $b_v=r_v+1$: $\min_X f_{\mathbf b}(X)=\nu_{\mathbf b}(H)$ and $\mathrm{cer}(G(H,\mathbf r))=R+\nu_{\mathbf b}(H)$. (The bijection with minimum cuts and the algorithms are not part of this statement.)
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 3, Theorem 3.1, equation (8)

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem flow {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) (hH : H.Colorable 2) :
    fmin H r = bMatchNum H (fun v => r v + 1) ∧
    cerNum (corona H r) = R r + bMatchNum H (fun v => r v + 1) := by sorry

end GalazkaWdowicka2026
