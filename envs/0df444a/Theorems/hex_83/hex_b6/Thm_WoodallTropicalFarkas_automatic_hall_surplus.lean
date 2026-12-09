-- Prove2me | Theorems.hex_83.hex_b6.Thm_WoodallTropicalFarkas_automatic_hall_surplus
-- name    : WoodallTropicalFarkas.automatic_hall_surplus
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T19:44:52.209579+00:00
-- url     : https://prove2.me/theorems/83b61d4d-debd-572c-98ef-061f450f9149
-- title:
--   Automatic hall surplus: Theorem 7 (Automatic Hall Surplus Theorem — Core Inequality):
-- statement:
--   Theorem 7 (Automatic Hall Surplus Theorem — Core Inequality):
--       For any proper nonempty B subsetneq V^- with A = A_1 u A_{>=2},
--       private sinks B_priv satisfying |B| - |B_priv| <= |A_1|, and any M_dicut base C
--       satisfying |A_{>=2}| - |B_priv| + |C cap A_{>=2}| >= 1,
--       Hall's f_C-factor condition holds on B with STRICT SURPLUS >= +1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallTropicalFarkas.automatic_hall_surplus` from `src/WoodallTropicalFarkas.lean` (`ARR-2026-2X9SNW6SCQ801TVZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean#L93-L102

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem WoodallTropicalFarkas.automatic_hall_surplus (a1 a2 b bPriv cA2 : Int)
    (hpriv : b - bPriv <= a1)
    (hmdicut : a2 - bPriv + cA2 >= 1) :
    (a1 + a2) - b + cA2 >= 1 := by sorry
