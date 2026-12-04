-- Prove2me | Theorems.hex_cd.hex_13.Thm_GalazkaWdowicka2026_ordinary
-- name    : GalazkaWdowicka2026.ordinary
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:17:38.523453+00:00
-- url     : https://prove2.me/theorems/cd136236-fb42-5bcc-9e11-9c7a0cb04d64
-- title:
--   Proposition 2.2: the ordinary domination number is R + tau(H)
-- statement:
--   For every base $H$ and all integers $r_v\ge1$, $\gamma(G(H,\mathbf r))=R+\tau(H)$, where $\tau(H)$ is the vertex cover number.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 2, Proposition 2.2

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem ordinary {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) :
    domNum (corona H r) = R r + coverNum H := by sorry

end GalazkaWdowicka2026
