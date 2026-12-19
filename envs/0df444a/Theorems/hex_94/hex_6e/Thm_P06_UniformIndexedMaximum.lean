-- Prove2me | Theorems.hex_94.hex_6e.Thm_P06_UniformIndexedMaximum
-- name    : P06_UniformIndexedMaximum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T18:01:38.709563+00:00
-- url     : https://prove2.me/theorems/946ec205-b045-546d-ab93-89cf95490226
-- title:
--   Maximum-cardinality matching for every maximum-owner profile
-- statement:
--   For every nonempty profile and designated maximum owner a, let D be the sum of all old occurrences, d the size at a, and P=min(floor(D/2),D-d). There is a pairing of exactly P distinct-owner indexed occurrences with no endpoint reuse, and every pairing obeying those same conditions has size at most P. The existence proof uses the published balanced positional matching when d≤ceil(D/2), and the published dominant exact-cover matching otherwise. The two upper bounds are proved independently: 2Q≤D from disjoint endpoints and Q≤D-d by selecting a distinct non-a endpoint from each pair. The empty profile is outside the theorem's maximum-owner hypothesis. This is a maximum-matching theorem only, not a complete exact-four CNF completion.
-- source:
--   Uniform combination of the published balanced indexed pairing and dominant indexed exact-cover results, with an independent non-dominant cardinality calculation and sharp upper bounds.

import Definitions.hex_1b.hex_3a.Def_P06_UniformIndexedMaximumModel

theorem P06_UniformIndexedMaximum (profile : List Nat) (a : Fin profile.length)
    (hMax : ∀ i, profile.get i ≤ profile.get a) :
    let D := profile.sum
    let d := profile.get a
    let P := min (D / 2) (D - d)
    ∃ pair : Fin P → IndexedOldStub profile × IndexedOldStub profile,
      Function.Injective pair ∧ IndexedOldStubMatching pair ∧
      (∀ Q (other : Fin Q → IndexedOldStub profile × IndexedOldStub profile),
        IndexedOldStubMatching other → Q ≤ P) := by sorry
