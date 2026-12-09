-- Prove2me | Theorems.hex_55.hex_b5.Thm_WoodallTropicalFarkas_one_corner_1_identity
-- name    : WoodallTropicalFarkas.one_corner_1_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:30.913118+00:00
-- url     : https://prove2.me/theorems/55b5d6dc-55f3-5db0-8fca-fa46a981ef51
-- title:
--   One corner 1 identity: Theorem 15f (1-Corner Block {1} = {(1,0)} WITH ARBITRARY b0..b3 >= 0):
-- statement:
--   Theorem 15f (1-Corner Block {1} = {(1,0)} WITH ARBITRARY b0..b3 >= 0):
--       Phi = 2*b0 + m12 + b3 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.one_corner_1_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L297-L304

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.one_corner_1_identity
    (m10 m12 f0_1 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 = b0 + b1 + b2 + b3)
    (ht0 : m10 = 3 * b0) :
    (m10 + m12) + b1 + b2 + 2 * b3 - f0_1 = 2 * b0 + m12 + b3 := by sorry
