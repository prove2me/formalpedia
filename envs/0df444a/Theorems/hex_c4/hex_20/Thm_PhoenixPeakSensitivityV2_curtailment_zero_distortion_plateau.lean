-- Prove2me | Theorems.hex_c4.hex_20.Thm_PhoenixPeakSensitivityV2_curtailment_zero_distortion_plateau
-- name    : PhoenixPeakSensitivityV2.curtailment_zero_distortion_plateau
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:07.022976+00:00
-- url     : https://prove2.me/theorems/c42019e2-6686-51f4-b4e9-6d705b0aefb7
-- title:
--   Curtailment zero distortion plateau: Theorem 7 (Exact Zero-Distortion Plateau for Centered Curtailment):
-- statement:
--   Theorem 7 (Exact Zero-Distortion Plateau for Centered Curtailment):
--       If `p i = pBase - deltaP` on `[a, a + D)` with `W + 2 * R <= D`, then for EVERY shift
--       `s <= 2 * R` (any window inside `[a, a + D)` with margin `R` on both sides):
--       `windowSum p (a + s) W = W * (pBase - deltaP)` identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.curtailment_zero_distortion_plateau` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L232-L242

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.curtailment_zero_distortion_plateau (p : Nat → Int) (pBase deltaP : Int)
    (a D W R s : Nat) (hD : W + 2 * R ≤ D) (hs : s ≤ 2 * R)
    (hflat : ∀ i, a ≤ i → i < a + D → p i = pBase - deltaP) :
    windowSum p (a + s) W = (W : Int) * (pBase - deltaP) := by sorry
