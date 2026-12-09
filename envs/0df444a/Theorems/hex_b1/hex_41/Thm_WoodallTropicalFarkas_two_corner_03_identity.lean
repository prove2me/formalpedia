-- Prove2me | Theorems.hex_b1.hex_41.Thm_WoodallTropicalFarkas_two_corner_03_identity
-- name    : WoodallTropicalFarkas.two_corner_03_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:12.983433+00:00
-- url     : https://prove2.me/theorems/b1419f7f-4de3-52e3-b106-b4d227ca9de9
-- title:
--   Two corner 03 identity: Theorem 15c (2-Corner Diagonal Cut {(0,0),(1,1)} WITH ARBITRARY b1, b2 >= 0):
-- statement:
--   Theorem 15c (2-Corner Diagonal Cut {(0,0),(1,1)} WITH ARBITRARY b1, b2 >= 0):
--       Phi = Md(3, c=2) + b1 + b2 >= 1 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.two_corner_03_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L271-L278

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.two_corner_03_identity
    (m03 m30 m31 m32 n3 c30 c31 c32 b1 b2 b3 : Int)
    (hs3 : m30 + m31 + m32 + (3 * b3 - m03) = 3 * n3 + 4 * (c30 + c31 + c32)) :
    (m30 + m31 + m32) + (b1 + b2 + 2 * b3) - (2 * n3 + 3 * c30 + 3 * c31 + 2 * c32) =
    ((n3 + c30 + c31 + 2 * c32) - b3 + m03) + b1 + b2 := by sorry
