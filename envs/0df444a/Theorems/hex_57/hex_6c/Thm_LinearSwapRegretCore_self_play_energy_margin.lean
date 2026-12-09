-- Prove2me | Theorems.hex_57.hex_6c.Thm_LinearSwapRegretCore_self_play_energy_margin
-- name    : LinearSwapRegretCore.self_play_energy_margin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:53:30.655505+00:00
-- url     : https://prove2.me/theorems/576c5c16-6949-5b02-a640-8f54cd07d416
-- title:
--   Self play energy margin: Theorem 2 (Universal Eq. (13) / Theorem 4 Self-Play Energy Margin):
-- statement:
--   Theorem 2 (Universal Eq. (13) / Theorem 4 Self-Play Energy Margin):
--       For ALL integers n, M : Int and ANY constant C <= 200 * M^4, choosing gamma := 320 * n * M^2
--       yields the exact 4x square margin over the Theorem 4 stability threshold 128 * n^2 * C:
--         gamma^2 = 102400 * n^2 * M^4 = 4 * (128 * n^2 * (200 * M^4)) >= 4 * (128 * n^2 * C)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LinearSwapRegretCore.self_play_energy_margin` from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L117-L152

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.self_play_energy_margin (n M C : Int) (hC : C ≤ 200 * (M * M * (M * M))) :
    let gamma := 320 * n * (M * M)
    gamma * gamma = 4 * (128 * (n * n) * (200 * (M * M * (M * M)))) ∧
    4 * (128 * (n * n) * C) ≤ gamma * gamma := by sorry
