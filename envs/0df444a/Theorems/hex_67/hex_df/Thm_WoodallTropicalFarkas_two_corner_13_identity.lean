-- Prove2me | Theorems.hex_67.hex_df.Thm_WoodallTropicalFarkas_two_corner_13_identity
-- name    : WoodallTropicalFarkas.two_corner_13_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:06.623959+00:00
-- url     : https://prove2.me/theorems/67df4bc3-e9e4-50e1-81cb-0b8bf4190199
-- title:
--   Two corner 13 identity: Theorem 15b (2-Corner Comparable Cut {(1,0),(1,1)} WITH ARBITRARY b0, b2 >= 0):
-- statement:
--   Theorem 15b (2-Corner Comparable Cut {(1,0),(1,1)} WITH ARBITRARY b0, b2 >= 0):
--       Phi = Md(1, c=1) + b0 + 2*b2 >= 1 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.two_corner_13_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L259-L269

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.two_corner_13_identity
    (m10 m12 m30 m31 m32 f0_1 f0_3 f1_1 f1_3 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 + f0_3 = b0 + b1 + b2 + b3)
    (hf1 : f1_1 + f1_3 = b0 + b1 + b2 + b3)
    (ht0 : m10 + m30 = 3 * b0)
    (ht2 : m12 + m32 = 3 * b2) :
    (m10 + m12 + m30 + m31 + m32) + b1 + b2 + 2 * b3 - (f0_1 + f0_3 + f1_3) =
    (f1_1 - b1 + m31) + b0 + 2 * b2 := by sorry
