-- Prove2me | Theorems.hex_c4.hex_1b.Thm_DemandTypeContracts_lemma_5_2
-- name    : DemandTypeContracts.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:32.287722+00:00
-- url     : https://prove2.me/theorems/c41bc5af-bfd6-57a7-839a-37742f9255c3
-- title:
--   Lemma 5.2 — one-coordinate adjacency characterization
-- statement:
--   A nonnegative set function belongs to the demand type of V iff after any change in at most one price coordinate, every previously demanded bundle has an adjacent demanded bundle.
--
--   Differences from the source:
--   - encoding: p, q differ by only one coordinate → p, q agree outside some coordinate i (p = q allowed); reason: for p = q the condition holds with T = S, so the characterization is unchanged
-- source:
--   arXiv:2604.15125v1, Lemma 5.2, p. 19

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma 5.2, p. 19. -/
theorem lemma_5_2 :
    ∀ {n : ℕ} (V : Cover n) (f : Valuation n), IsDemandCover V →
      (f ∈ demandType V ↔
        NonnegativeValuation f ∧ ∀ p q, DifferInAtMostOneCoordinate p q →
          ∀ S, IsDemanded f p S →
            ∃ T, IsDemanded f q T ∧ T ∈ adjacentBundles V S) := by sorry

end DemandTypeContracts
