-- Prove2me | Theorems.hex_97.hex_95.Thm_WoodallTropicalFarkas_three_corner_star_B_identity
-- name    : WoodallTropicalFarkas.three_corner_star_B_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:45:51.509404+00:00
-- url     : https://prove2.me/theorems/979568eb-392f-5739-ac6e-2fd2106f5f12
-- title:
--   Three corner star B identity: Theorem 14b (3-Corner Star Type B {(1,0),(0,1),(1,1)} WITH ARBITRARY SINK BLOCK b0 >= 0):
-- statement:
--   Theorem 14b (3-Corner Star Type B {(1,0),(0,1),(1,1)} WITH ARBITRARY SINK BLOCK b0 >= 0):
--       Phi = Md(1, c=1) + Md(2, c=0) + b0 >= 2 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.three_corner_star_B_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L239-L249

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.three_corner_star_B_identity
    (m10 m12 m20 m21 m30 m31 m32 f0_1 f0_2 f0_3 f1_1 f1_2 f1_3 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 + f0_2 + f0_3 = b0 + b1 + b2 + b3)
    (hf1 : f1_1 + f1_2 + f1_3 = b0 + b1 + b2 + b3)
    (ht0 : m10 + m20 + m30 = 3 * b0) :
    (m10 + m12 + m20 + m21 + m30 + m31 + m32) + b1 + b2 + 2 * b3
    - (f0_1 + f1_2 + f0_3 + f1_3) =
    (f1_1 - b1 + m21 + m31) + (f0_2 - b2 + m12 + m32) + b0 := by sorry
