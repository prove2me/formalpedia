-- Prove2me | Theorems.hex_62.hex_1e.Thm_P06DoubleCover_double_cover_intersection_correction
-- name    : P06DoubleCover.double_cover_intersection_correction
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:22:15.277343+00:00
-- url     : https://prove2.me/theorems/621ebac4-a570-5c27-b965-e397d9a72263
-- title:
--   Formal correction for a cover with pairwise overlaps
-- statement:
--   Let a finite family of Boolean clauses have no repeated variable within any clause. Associate to each clause its falsifying-cube indicator polynomial over F₂, and associate to every compatible pair of clauses the indicator polynomial of their intersection, with shared literals included only once. Suppose the union of the clause-falsification cubes is exactly the set where a given affine polynomial evaluates to 1, and no Boolean assignment belongs to three distinct falsification cubes. Then, as a formal identity in the free multivariate polynomial ring over F₂, the affine polynomial equals the sum of the clause indicators plus the sum of the indicators of all nonempty pairwise intersections. The equality is asserted in the polynomial ring itself, not only pointwise on Boolean assignments.
-- source:
--   P06 candidate event P06:403; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_bb.hex_f9.Def_T69P06DoubleCover

theorem P06DoubleCover.double_cover_intersection_correction {k : ℕ} (clauses : Finset (Finset (Fin k × Bool))) (hNoRepeated : ∀ clause ∈ clauses, ∀ l₁ ∈ clause, ∀ l₂ ∈ clause, l₁.1 = l₂.1 → l₁ = l₂) (constant : P06DoubleCover.F2) (coeff : Fin k → P06DoubleCover.F2) (hCover : P06DoubleCover.IsDoubleCover clauses constant coeff) : P06DoubleCover.affineTarget constant coeff = (∑ clause ∈ clauses, P06DoubleCover.clauseViolation clause) + P06DoubleCover.pairIntersectionCorrection clauses := by sorry
