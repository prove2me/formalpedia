-- Prove2me | Theorems.hex_b3.hex_31.Thm_Airr_8SKAEV_char3_mQ_val2
-- name    : Airr_8SKAEV.char3_mQ_val2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:47:58.550781+00:00
-- url     : https://prove2.me/theorems/b331172b-8668-5767-a818-a8cede09119f
-- title:
--   Char3 m Q val2 (ARR-2026-3YDP7YA3R08SKAEV)
-- statement:
--   Formalized theorem `Airr_8SKAEV.char3_mQ_val2` from **Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing, and Multi-Tier Separation** (`ARR-2026-3YDP7YA3R08SKAEV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyPeisertDistanceSNFCore.lean` (`ARR-2026-3YDP7YA3R08SKAEV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing,", AIRR.SCIENCE record ARR-2026-3YDP7YA3R08SKAEV, https://airr.science/papers/ARR-2026-3YDP7YA3R08SKAEV/ — src/lean/PaleyPeisertDistanceSNFCore.lean#L219-L277

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem Airr_8SKAEV.char3_mQ_val2 (s : Nat) (hs : s ≥ 2) :
    let q := 3 ^ (2 * s)
    4 ∣ (9 * q * q - 37 * q + 36) ∧
    9 ∣ ((9 * q * q - 37 * q + 36) / 4) ∧
    ¬ (27 ∣ ((9 * q * q - 37 * q + 36) / 4)) := by sorry
