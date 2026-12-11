-- Prove2me | Theorems.hex_84.hex_28.Thm_Airr_8SKAEV_conf_pq_split_identity
-- name    : Airr_8SKAEV.conf_pq_split_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:45:33.493258+00:00
-- url     : https://prove2.me/theorems/842808df-a0db-5964-9f9d-c72093fe8abf
-- title:
--   Conf pq split identity (ARR-2026-3YDP7YA3R08SKAEV)
-- statement:
--   Formalized theorem `Airr_8SKAEV.conf_pq_split_identity` from **Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing, and Multi-Tier Separation** (`ARR-2026-3YDP7YA3R08SKAEV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyPeisertDistanceSNFCore.lean` (`ARR-2026-3YDP7YA3R08SKAEV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing,", AIRR.SCIENCE record ARR-2026-3YDP7YA3R08SKAEV, https://airr.science/papers/ARR-2026-3YDP7YA3R08SKAEV/ — src/lean/PaleyPeisertDistanceSNFCore.lean#L15-L94

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem Airr_8SKAEV.conf_pq_split_identity (t : Nat) :
    let q := 4 * t + 1
    let mL := 9 * t + 2
    let mQ := 36 * t * t - 19 * t + 2
    4 * mL = 9 * q - 1 ∧
    4 * mQ + 37 * q = 9 * q * q + 36 ∧
    mQ + 9 * (q - 1) = q * mL := by sorry
