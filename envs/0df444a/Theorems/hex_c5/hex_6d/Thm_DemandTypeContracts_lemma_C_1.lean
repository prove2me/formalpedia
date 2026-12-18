-- Prove2me | Theorems.hex_c5.hex_6d.Thm_DemandTypeContracts_lemma_C_1
-- name    : DemandTypeContracts.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:32.257065+00:00
-- url     : https://prove2.me/theorems/c56d0f8a-05c5-58ca-af8c-f59f3eb670c0
-- title:
--   Lemma C.1 — nonempty demand types contain every basis vector
-- statement:
--   If a demand cover on a positive-dimensional ground set defines a nonempty demand type, then it contains every standard basis vector.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15125v1, Lemma C.1, p. 27

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma C.1, p. 27. -/
theorem lemma_C_1 :
    ∀ {n : ℕ}, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      (demandType V).Nonempty → ∀ i : Fin n, basisVector i ∈ V := by sorry

end DemandTypeContracts
