-- Prove2me | Theorems.hex_a9.hex_8c.Thm_Airr_8SKAEV_conf_unimodular_det_factor_coprime
-- name    : Airr_8SKAEV.conf_unimodular_det_factor_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:46:25.70818+00:00
-- url     : https://prove2.me/theorems/a98cab6a-73b6-5f95-a322-ca158c9eb7e3
-- title:
--   Conf unimodular det factor coprime (ARR-2026-3YDP7YA3R08SKAEV)
-- statement:
--   Formalized theorem `Airr_8SKAEV.conf_unimodular_det_factor_coprime` from **Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing, and Multi-Tier Separation** (`ARR-2026-3YDP7YA3R08SKAEV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyPeisertDistanceSNFCore.lean` (`ARR-2026-3YDP7YA3R08SKAEV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing,", AIRR.SCIENCE record ARR-2026-3YDP7YA3R08SKAEV, https://airr.science/papers/ARR-2026-3YDP7YA3R08SKAEV/ — src/lean/PaleyPeisertDistanceSNFCore.lean#L132-L145

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem Airr_8SKAEV.conf_unimodular_det_factor_coprime (p q c : Int) (hp : p ∣ q) :
    Int.gcd p (1 - c * q) = 1 := by sorry
