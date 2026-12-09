-- Prove2me | Theorems.hex_cf.hex_ff.Thm_WoodallTropicalFarkas_one_corner_3_identity
-- name    : WoodallTropicalFarkas.one_corner_3_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:46:37.1609+00:00
-- url     : https://prove2.me/theorems/cfff60e6-d6a6-5bad-95a7-0ba1d7a4b54f
-- title:
--   One corner 3 identity: Theorem 15g (1-Corner Block {3} = {(1,1)} WITH ARBITRARY b0..b3 >= 0):
-- statement:
--   Theorem 15g (1-Corner Block {3} = {(1,1)} WITH ARBITRARY b0..b3 >= 0):
--       Phi = b0 + 2*b1 + 2*b2 >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.one_corner_3_identity` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L306-L314

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.one_corner_3_identity
    (m30 m31 m32 f0_3 f1_3 b0 b1 b2 b3 : Int)
    (hf0 : f0_3 = b0 + b1 + b2 + b3)
    (hf1 : f1_3 = b0 + b1 + b2 + b3)
    (ht0 : m30 = 3 * b0) (ht1 : m31 = 3 * b1) (ht2 : m32 = 3 * b2) :
    (m30 + m31 + m32) + b1 + b2 + 2 * b3 - (f0_3 + f1_3) = b0 + 2 * b1 + 2 * b2 := by sorry
