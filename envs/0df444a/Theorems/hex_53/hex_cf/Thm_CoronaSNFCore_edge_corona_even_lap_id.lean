-- Prove2me | Theorems.hex_53.hex_cf.Thm_CoronaSNFCore_edge_corona_even_lap_id
-- name    : CoronaSNFCore.edge_corona_even_lap_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:03:49.939098+00:00
-- url     : https://prove2.me/theorems/53cf67de-d6aa-579f-adf5-9c14a845bad5
-- title:
--   Edge corona even lap id: Exact even-k Laplacian incidence-parity identity (k = 2*r, B*B^T = Q = 2*D - L):
-- statement:
--   Exact even-k Laplacian incidence-parity identity (k = 2*r, B*B^T = Q = 2*D - L):
--       L + (2 * r) * D - r * (2 * D - L) = (r + 1) * L.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.edge_corona_even_lap_id` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L156-L167

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.edge_corona_even_lap_id (L D r : Int) :
    L + (2 * r) * D - r * (2 * D - L) = (r + 1) * L := by sorry
