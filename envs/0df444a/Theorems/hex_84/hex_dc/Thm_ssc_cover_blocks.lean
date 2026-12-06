-- Prove2me | Theorems.hex_84.hex_dc.Thm_ssc_cover_blocks
-- name    : ssc_cover_blocks
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:28.938201+00:00
-- url     : https://prove2.me/theorems/84dc787e-b6c6-5404-8f4a-3555dca6be8b
-- title:
--   The row and column constraints of the sparse set cover reduction preserve every budget
-- statement:
--   For arbitrary partitions of the elements and input sets, there is a cover of size at most $r$ exactly when incidence edges can be selected blockwise so that each element uses exactly one edge in its column and the sum of distinct selected set indices per row is at most $r$.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Lemma 4.5, semantic correctness of row and column constraints, p. 9

import Definitions.hex_a2.hex_f6.Def_SscBlocks

theorem ssc_cover_blocks {n m z : ℕ} (sets : Fin m → Finset (Fin n)) (r : ℕ)
    (row : Fin m → Fin z) (col : Fin n → Fin z) :
    (∃ S : Finset (Fin m), Ssc.covered sets S = Finset.univ ∧ S.card ≤ r) ↔
    ∃ B : Ssc.Blocks n m z, Ssc.admissible sets row col B ∧ Ssc.coveredColumns col B ∧
      Finset.univ.sum (fun p => (Ssc.usedRow B p).card) ≤ r := by sorry
