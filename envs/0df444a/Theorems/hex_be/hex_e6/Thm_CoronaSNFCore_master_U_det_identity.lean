-- Prove2me | Theorems.hex_be.hex_e6.Thm_CoronaSNFCore_master_U_det_identity
-- name    : CoronaSNFCore.master_U_det_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:02:52.646568+00:00
-- url     : https://prove2.me/theorems/bee6a7f1-4f7e-5f3b-bd97-d98efe877db8
-- title:
--   Master U det identity: Exact 2x2 block-determinant identity for the reduced 2n x 2n block of Theorem 3.1:
-- statement:
--   Exact 2x2 block-determinant identity for the reduced 2n x 2n block of Theorem 3.1:
--       (1 - (alpha + beta)*m) * (k * alpha) - ((k - 1)*alpha*m) * (-alpha)
--       = alpha * (k - (alpha + k*beta)*m).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.master_U_det_identity` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L70-L106

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.master_U_det_identity (m alpha beta k : Int) :
    (1 - (alpha + beta) * m) * (k * alpha) - ((k - 1) * alpha * m) * (-alpha)
      = alpha * (k - (alpha + k * beta) * m) := by sorry
