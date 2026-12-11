-- Prove2me | Theorems.hex_d4.hex_fa.Thm_Airr_8SKAEV_stickelberger_weight_check
-- name    : Airr_8SKAEV.stickelberger_weight_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:47:15.400525+00:00
-- url     : https://prove2.me/theorems/d4fa9d71-88df-5dc2-afcc-8e4dde5114e7
-- title:
--   Stickelberger weight check
-- statement:
--   ============================================================================ 3. Stickelberger Weight, CRT Gluing Bound, and Peisert Recurrence ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8SKAEV.stickelberger_weight_check` from `src/lean/PaleyPeisertDistanceSNFCore.lean` (`ARR-2026-3YDP7YA3R08SKAEV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing,", AIRR.SCIENCE record ARR-2026-3YDP7YA3R08SKAEV, https://airr.science/papers/ARR-2026-3YDP7YA3R08SKAEV/ — src/lean/PaleyPeisertDistanceSNFCore.lean#L315-L333

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem Airr_8SKAEV.stickelberger_weight_check (p : Nat) (hp : p ≥ 3) (hodd : p % 2 = 1) :
    let a := (p + 1) / 2
    let b := (p - 1) / 2
    a + b = p ∧ a * a - b * b = p := by sorry
