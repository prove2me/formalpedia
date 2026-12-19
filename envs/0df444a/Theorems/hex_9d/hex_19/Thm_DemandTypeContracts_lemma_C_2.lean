-- Prove2me | Theorems.hex_9d.hex_19.Thm_DemandTypeContracts_lemma_C_2
-- name    : DemandTypeContracts.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:39.320991+00:00
-- url     : https://prove2.me/theorems/9d1989c1-01e1-5f72-9237-3e8d6cd789e7
-- title:
--   Lemma C.2 — distinct covers can define one nonempty type
-- statement:
--   Some positive dimension has two unequal demand covers that define the same nonempty demand type.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15125v1, Lemma C.2, p. 27

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma C.2, p. 27. -/
theorem lemma_C_2 :
    ∃ (n : ℕ) (V V' : Cover n), 0 < n ∧ IsDemandCover V ∧ IsDemandCover V' ∧
      V ≠ V' ∧ demandType V = demandType V' ∧ (demandType V).Nonempty := by sorry

end DemandTypeContracts
