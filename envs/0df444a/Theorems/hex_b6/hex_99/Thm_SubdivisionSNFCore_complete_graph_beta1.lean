-- Prove2me | Theorems.hex_b6.hex_99.Thm_SubdivisionSNFCore_complete_graph_beta1
-- name    : SubdivisionSNFCore.complete_graph_beta1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T04:54:28.795926+00:00
-- url     : https://prove2.me/theorems/b69954f8-463b-5994-a47c-cae78994ec01
-- title:
--   Complete graph beta1: 14. Complete graph cycle rank identity
-- statement:
--   14. Complete graph cycle rank identity
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.complete_graph_beta1` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ â€” src/lean/SubdivisionSNFCore.lean#L147-L164

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.complete_graph_beta1 (n : Nat) (_hn : n >= 1) :
    (n * (n - 1)) / 2 - (n - 1) = ((n - 1) * (n - 2)) / 2 := by sorry
