-- Prove2me | Theorems.hex_89.hex_d9.Thm_KidneyCore_lemma_7
-- name    : KidneyCore.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:39.269707+00:00
-- url     : https://prove2.me/theorems/89d94b1e-b056-595b-bf55-c777ab03db26
-- title:
--   Lemma 7 — matching from absence of a large empty rectangle
-- statement:
--   If a balanced bipartite graph has $q$ vertices on each side and no edge-free rectangle with at least $h$ vertices on each side, then it has a matching of size at least $q-h$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Lemma 7

import Definitions.hex_ee.hex_7d.Def_KidneyCore_IsBinaryAssignmentValuation

namespace KidneyCore

/-- Lemma 7, arXiv:2602.10725v2, p. 41: no large empty rectangle implies a matching of size at
least `q-h`. -/
theorem lemma_7 {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (edge : L → R → Prop) (q h : ℕ)
    (hL : Fintype.card L = q) (hR : Fintype.card R = q)
    (hrect : ¬ ∃ X : Finset L, ∃ Y : Finset R,
      h ≤ X.card ∧ h ≤ Y.card ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ edge x y) :
    HasBipartiteMatchingSizeAtLeast edge (q - h) := by sorry

end KidneyCore
