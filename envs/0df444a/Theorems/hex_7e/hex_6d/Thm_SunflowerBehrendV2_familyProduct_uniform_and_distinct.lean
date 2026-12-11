-- Prove2me | Theorems.hex_7e.hex_6d.Thm_SunflowerBehrendV2_familyProduct_uniform_and_distinct
-- name    : SunflowerBehrendV2.familyProduct_uniform_and_distinct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:51:01.058511+00:00
-- url     : https://prove2.me/theorems/7e6db88f-1ae5-5d79-8ecb-94d7d0caec18
-- title:
--   Family Product uniform and distinct: Theorem 2.1 (Uniformity & Pairwise Distinctness of Abbott-Hanson Product Family):
-- statement:
--   Theorem 2.1 (Uniformity & Pairwise Distinctness of Abbott-Hanson Product Family):
--       If F is k-uniform (elements < U) and G is l-uniform, then F ⊠_U G is (k+l)-uniform
--       of exact cardinality |F| * |G| with all members pairwise distinct!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SunflowerBehrendV2.familyProduct_uniform_and_distinct` from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L558-L650

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.familyProduct_uniform_and_distinct {U k l : Nat} {F G : List (List Nat)}
    (hFU : ∀ A ∈ F, ∀ x ∈ A, x < U)
    (hFk : AllUniform k F) (hGl : AllUniform l G)
    (hFdist : PairwiseDistinctSets F) (hGdist : PairwiseDistinctSets G) :
    (familyProduct U F G).length = F.length * G.length ∧
    AllUniform (k + l) (familyProduct U F G) ∧
    PairwiseDistinctSets (familyProduct U F G) := by sorry
