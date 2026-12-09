-- Prove2me | Theorems.hex_af.hex_e3.Thm_WoodallTropicalFarkas_automatic_hall_deg1_only
-- name    : WoodallTropicalFarkas.automatic_hall_deg1_only
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:45:04.633016+00:00
-- url     : https://prove2.me/theorems/afe38554-9897-5f32-8d4e-03ed13041800
-- title:
--   Automatic hall deg1 only: Theorem 8: Degenerate case A_{>=2} = empty gives Hall surplus >= (tau - 1)*|B| >= 1
-- statement:
--   Theorem 8: Degenerate case A_{>=2} = empty gives Hall surplus >= (tau - 1)*|B| >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.automatic_hall_deg1_only` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L104-L110

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.automatic_hall_deg1_only (tau a1 b : Int)
    (htau : tau >= 2) (hb : b >= 1) (hedge : a1 = tau * b) :
    a1 - b >= 1 := by sorry
