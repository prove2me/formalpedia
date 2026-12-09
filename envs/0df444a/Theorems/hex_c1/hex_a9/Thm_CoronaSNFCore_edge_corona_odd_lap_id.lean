-- Prove2me | Theorems.hex_c1.hex_a9.Thm_CoronaSNFCore_edge_corona_odd_lap_id
-- name    : CoronaSNFCore.edge_corona_odd_lap_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:04:24.207184+00:00
-- url     : https://prove2.me/theorems/c1a94d66-9fff-5c75-871d-8ad02cdb61ac
-- title:
--   Edge corona odd lap id: Exact odd-k Laplacian incidence-parity identity (k = 2*r + 1, B*B^T = Q = 2*D - L):
-- statement:
--   Exact odd-k Laplacian incidence-parity identity (k = 2*r + 1, B*B^T = Q = 2*D - L):
--       L + (2 * r + 1) * D - r * (2 * D - L) = (r + 1) * L + D.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.edge_corona_odd_lap_id` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L169-L175

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.edge_corona_odd_lap_id (L D r : Int) :
    L + (2 * r + 1) * D - r * (2 * D - L) = (r + 1) * L + D := by sorry
