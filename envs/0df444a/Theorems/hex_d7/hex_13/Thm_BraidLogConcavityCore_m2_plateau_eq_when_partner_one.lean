-- Prove2me | Theorems.hex_d7.hex_13.Thm_BraidLogConcavityCore_m2_plateau_eq_when_partner_one
-- name    : BraidLogConcavityCore.m2_plateau_eq_when_partner_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:03:01.475277+00:00
-- url     : https://prove2.me/theorems/d713a34a-2542-5296-af0f-2834bc8a8487
-- title:
--   M2 plateau eq when partner one: Exact equality characterization: `L_plat = |P - Q|` holds whenever `P = Q`, `|P - Q| = 1`,
-- statement:
--   Exact equality characterization: `L_plat = |P - Q|` holds whenever `P = Q`, `|P - Q| = 1`,
--       or the unique maximal twist lies in the larger-sum pair with partner equal to `1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BraidLogConcavityCore.m2_plateau_eq_when_partner_one` from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L273-L280

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.m2_plateau_eq_when_partner_one (p1 p2 q2 : Nat)
    (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) (hdom : p1 + p2 < 1 + q2) :
    m2Plateau p1 p2 1 q2 = natAbsDiff (p1 + p2) (1 + q2) := by sorry
