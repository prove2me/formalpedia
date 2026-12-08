-- Prove2me | Theorems.hex_5a.hex_17.Thm_SubdivisionSNFCore_odd_k_coprime_2
-- name    : SubdivisionSNFCore.odd_k_coprime_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T04:49:38.763337+00:00
-- url     : https://prove2.me/theorems/5a172bd8-4223-5671-a028-44ed21035939
-- title:
--   Odd k coprime 2: 11. Unit parity of odd k (coprime to 2^e)
-- statement:
--   11. Unit parity of odd k (coprime to 2^e)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.odd_k_coprime_2` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ â€” src/lean/SubdivisionSNFCore.lean#L132-L134

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.odd_k_coprime_2 (t : Nat) :
    ((2 * t + 1 : Int) % 2) = 1 := by sorry
