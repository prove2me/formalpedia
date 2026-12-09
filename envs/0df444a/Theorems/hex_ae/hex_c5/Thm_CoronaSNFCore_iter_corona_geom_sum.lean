-- Prove2me | Theorems.hex_ae.hex_c5.Thm_CoronaSNFCore_iter_corona_geom_sum
-- name    : CoronaSNFCore.iter_corona_geom_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:02:27.995371+00:00
-- url     : https://prove2.me/theorems/aec5056b-fe56-5b8b-912e-7b5cde219344
-- title:
--   Iter corona geom sum: Closed-form geometric-series identity for iterated corona towers:
-- statement:
--   Closed-form geometric-series identity for iterated corona towers:
--       k * iterSatCount k r + 1 = (k + 1)^r for all k, r : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.iter_corona_geom_sum` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L29-L45

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.iter_corona_geom_sum (k : Nat) : ∀ r : Nat,
    k * iterSatCount k r + 1 = (k + 1) ^ r := by sorry
