-- Prove2me | Theorems.hex_a3.hex_56.Thm_GlobalTheory_exists_rowPerm_leadingMinors_not_mem
-- name    : GlobalTheory.exists_rowPerm_leadingMinors_not_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:23.52198+00:00
-- url     : https://prove2.me/theorems/a356b2df-1d19-4e16-9d98-673ba5695d61
-- title:
--   Global Theory: exists row Perm leading Minors not mem
-- statement:
--   The Global Theory construction uses the exists row Perm leading Minors not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRowPermLeadingMinorsNotMem.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRowPermLeadingMinorsNotMem.lean#L81-L87

import Mathlib
import Definitions.hex_e6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRowPermLeadingMinorsNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_rowPerm_leadingMinors_not_mem : ∀ (R : Type) [CommRing R] (n : ℕ)
    (T : Matrix (Fin n) (Fin n) R) (p : Ideal R), p.IsPrime → T.det ∉ p →
    ∃ w : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
      ((T.submatrix w id).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ∉ p := by sorry
