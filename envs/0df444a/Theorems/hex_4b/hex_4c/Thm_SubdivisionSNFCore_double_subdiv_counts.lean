-- Prove2me | Theorems.hex_4b.hex_4c.Thm_SubdivisionSNFCore_double_subdiv_counts
-- name    : SubdivisionSNFCore.double_subdiv_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T04:20:07.213187+00:00
-- url     : https://prove2.me/theorems/4b4cc5ea-5cb7-553b-89a2-aa18c9e100f6
-- title:
--   Double subdiv counts: 5. Double subdivision identity Sub_2(Sub_{2r}(G)) has vertex/edge counts of Sub_{4r}(G)
-- statement:
--   5. Double subdivision identity Sub_2(Sub_{2r}(G)) has vertex/edge counts of Sub_{4r}(G)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.double_subdiv_counts` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ — src/lean/SubdivisionSNFCore.lean#L51-L57

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.double_subdiv_counts (n m r : Nat) (hr : r >= 1) :
    (n + (2 * r - 1) * m) + 2 * r * m = n + (4 * r - 1) * m := by sorry
