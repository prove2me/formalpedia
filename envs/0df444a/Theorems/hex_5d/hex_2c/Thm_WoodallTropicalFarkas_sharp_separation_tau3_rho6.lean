-- Prove2me | Theorems.hex_5d.hex_2c.Thm_WoodallTropicalFarkas_sharp_separation_tau3_rho6
-- name    : WoodallTropicalFarkas.sharp_separation_tau3_rho6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:47:20.017218+00:00
-- url     : https://prove2.me/theorems/5d2c84b1-8e71-5e83-b442-efa7410d51f9
-- title:
--   Sharp separation tau3 rho6: Theorem 22 (Exact Sharpness at tau = 3, rho = 6 — 42-Vertex Simple Symmetric Ring):
-- statement:
--   Theorem 22 (Exact Sharpness at tau = 3, rho = 6 — 42-Vertex Simple Symmetric Ring):
--       |A_i|=6, |B_i|=8, k=5 gives exact cyclic Farkas defect Phi = -3 < 0
--       while every complement M_dicut surplus is +1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.sharp_separation_tau3_rho6` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L424-L432

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.sharp_separation_tau3_rho6 :
    let a := (6 : Int); let b := (8 : Int); let k := (5 : Int); let rho := (6 : Int)
    (4 * a = 3 * b) /\
    (2 * a - (b + b - k) >= 1) /\
    (3 * k - 3 * rho = -3) := by sorry
