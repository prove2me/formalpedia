-- Prove2me | Theorems.hex_7d.hex_e1.Thm_CoronaSNFCore_iter_corona_vertex_count
-- name    : CoronaSNFCore.iter_corona_vertex_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:04:15.331698+00:00
-- url     : https://prove2.me/theorems/7de103f9-182a-52ec-8f6b-9ee0be703b0e
-- title:
--   Iter corona vertex count: Total vertex count of an r-iterated homogeneous k-corona on n base vertices:
-- statement:
--   Total vertex count of an r-iterated homogeneous k-corona on n base vertices:
--       n + n * k * iterSatCount k r = n * (k + 1)^r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.iter_corona_vertex_count` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L47-L55

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.iter_corona_vertex_count (n k r : Nat) :
    n + n * (k * iterSatCount k r) = n * (k + 1) ^ r := by sorry
