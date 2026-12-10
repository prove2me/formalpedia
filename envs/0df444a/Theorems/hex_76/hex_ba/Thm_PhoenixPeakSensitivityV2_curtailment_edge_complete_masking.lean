-- Prove2me | Theorems.hex_76.hex_ba.Thm_PhoenixPeakSensitivityV2_curtailment_edge_complete_masking
-- name    : PhoenixPeakSensitivityV2.curtailment_edge_complete_masking
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:13.322452+00:00
-- url     : https://prove2.me/theorems/76ba8ff8-d4c3-59c3-9106-a8af66fc89a1
-- title:
--   Curtailment edge complete masking: Theorem 8 (Exact Complete Masking at Curtailment Edge):
-- statement:
--   Theorem 8 (Exact Complete Masking at Curtailment Edge):
--       If `p i = pBase` on `[t0, t0 + W)` and `p i = pBase - deltaP` on `[t0 + W, t0 + 2*W)`
--       (setting `tEdge = t0 + W >= W`), shifting a `W`-minute window by `-W` across `tEdge`
--       changes the window sum by exactly `W * deltaP`, masking 100% of the curtailment depth.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.curtailment_edge_complete_masking` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L244-L256

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.curtailment_edge_complete_masking (p : Nat → Int) (pBase deltaP : Int)
    (t0 W : Nat)
    (hpre : ∀ i, t0 ≤ i → i < t0 + W → p i = pBase)
    (hcurt : ∀ i, t0 + W ≤ i → i < t0 + 2 * W → p i = pBase - deltaP) :
    windowSum p t0 W - windowSum p (t0 + W) W = (W : Int) * deltaP := by sorry
