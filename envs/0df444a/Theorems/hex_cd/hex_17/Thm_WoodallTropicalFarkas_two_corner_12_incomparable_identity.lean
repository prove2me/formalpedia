-- Prove2me | Theorems.hex_cd.hex_17.Thm_WoodallTropicalFarkas_two_corner_12_incomparable_identity
-- name    : WoodallTropicalFarkas.two_corner_12_incomparable_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:19.164832+00:00
-- url     : https://prove2.me/theorems/cd1737d6-09c3-5281-86d1-6c40e7fdefdb
-- title:
--   Two corner 12 incomparable identity: Theorem 15d (2-Corner Incomparable Pair {(1,0),(0,1)} WITH ARBITRARY b0, b3 >= 0):
-- statement:
--   Theorem 15d (2-Corner Incomparable Pair {(1,0),(0,1)} WITH ARBITRARY b0, b3 >= 0):
--       Phi = Md(1, c=1) + Md(2, c=0) + b0 >= 2 identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.two_corner_12_incomparable_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L280-L289

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.two_corner_12_incomparable_identity
    (m10 m12 m20 m21 f0_1 f0_2 f1_1 f1_2 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 + f0_2 = b0 + b1 + b2 + b3)
    (hf1 : f1_1 + f1_2 = b0 + b1 + b2 + b3)
    (ht0 : m10 + m20 = 3 * b0) :
    (m10 + m12 + m20 + m21) + b1 + b2 + 2 * b3 - (f0_1 + f1_2) =
    (f1_1 - b1 + m21) + (f0_2 - b2 + m12) + b0 := by sorry
