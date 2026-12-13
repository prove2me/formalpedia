-- Prove2me | Theorems.hex_87.hex_ef.Thm_JezernikReineke2026_G_bound_vertex
-- name    : JezernikReineke2026.G_bound_vertex
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:30.898915+00:00
-- url     : https://prove2.me/theorems/87ef5833-b98f-597d-b0da-1d588e1e33f9
-- title:
--   Proposition 3.12 proof: the bound on G at the vertex
-- statement:
--   For real d, r, u, w with w >= 0 and d - 3(d - r - w) <= 3w/2: G = -u^2 + w(3u - w - 2r) satisfies G <= 5w^2/4 - 2rw and G <= -w(27r - 10d)/6.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, proof of Proposition 3.12, footnote

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem G_bound_vertex (d r u w : ℝ) (hw : 0 ≤ w) (hvert : d - 3 * (d - r - w) ≤ 3 * w / 2) :
    -u ^ 2 + w * (3 * u - w - 2 * r) ≤ 5 * w ^ 2 / 4 - 2 * r * w ∧
      -u ^ 2 + w * (3 * u - w - 2 * r) ≤ -w * (27 * r - 10 * d) / 6 := by
  sorry

end JezernikReineke2026
