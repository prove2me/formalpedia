-- Prove2me | Theorems.hex_99.hex_aa.Thm_DemandTypeContracts_lemma_D_2
-- name    : DemandTypeContracts.lemma_D_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:23.439186+00:00
-- url     : https://prove2.me/theorems/99aa25f3-07f0-5537-89d6-104102d389ba
-- title:
--   Lemma D.2 (corrected: distinct bundles and nonzero normal)
-- statement:
--   A nonzero ternary vector is a geometric facet normal of a nonnegative set function iff at some real price exactly two distinct bundles are demanded and their characteristic-vector difference is that vector.
--
--   Differences from the source:
--   - correction: the printed statement permits v=0 and S=T → v is nonzero and S≠T; reason: 0 cannot be normal to a facet, while v=0 with S=T makes the printed right side possible and the left side false; the proof uses two-element demand sets
-- source:
--   arXiv:2604.15125v1, Lemma D.2, p. 28

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma D.2, p. 28, with the source's impossible zero-vector
boundary removed. -/
theorem lemma_D_2 :
    ∀ {n : ℕ} (f : Valuation n) (v : SignedVector n),
      NonnegativeValuation f → IsTernary v → v ≠ 0 →
      (v ∈ facetNormals f ↔
        ∃ (p : Price n) (S T : Bundle n), S ≠ T ∧ demandSet f p = {S, T} ∧
          (∀ i, indicator S i - indicator T i = v i)) := by sorry

end DemandTypeContracts
