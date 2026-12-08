-- Prove2me | Theorems.hex_80.hex_10.Thm_SubdivisionSNFCore_subdiv_order_id
-- name    : SubdivisionSNFCore.subdiv_order_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T03:57:10.895344+00:00
-- url     : https://prove2.me/theorems/801036ed-f5ad-5c3d-96e3-053cd818ccee
-- title:
--   Subdiv order id: 1. Vertex and edge count conservation under k-subdivision
-- statement:
--   1. Vertex and edge count conservation under k-subdivision
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.subdiv_order_id` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ — src/lean/SubdivisionSNFCore.lean#L11-L15

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.subdiv_order_id (n m k : Nat) (hk : k >= 1) :
    n + (k - 1) * m + m = n + k * m := by sorry
