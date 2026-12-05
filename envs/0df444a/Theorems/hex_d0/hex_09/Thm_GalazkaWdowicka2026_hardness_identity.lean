-- Prove2me | Theorems.hex_d0.hex_09.Thm_GalazkaWdowicka2026_hardness_identity
-- name    : GalazkaWdowicka2026.hardness_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:53:07.578732+00:00
-- url     : https://prove2.me/theorems/d0091dbb-5bb7-55db-8854-48e784b29a7d
-- title:
--   Proposition 5.2: the identity behind NP-hardness
-- statement:
--   If $d_H(v)\ge3$ and $r_v=d_H(v)-2$ at every vertex, then $\mathrm{cer}(G(H,\mathbf r))=R+m-\alpha(H)$, stated additively as $\mathrm{cer}(G(H,\mathbf r))+\alpha(H)=R+m$. (The NP-hardness and NP-membership claims are not part of this statement.)
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 5, Proposition 5.2, displayed identity

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem hardness_identity {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (h3 : ∀ v, 3 ≤ H.degree v)
    (hr : ∀ v, r v = H.degree v - 2) :
    cerNum (corona H r) + H.indepNum = R r + H.edgeFinset.card := by sorry

end GalazkaWdowicka2026
