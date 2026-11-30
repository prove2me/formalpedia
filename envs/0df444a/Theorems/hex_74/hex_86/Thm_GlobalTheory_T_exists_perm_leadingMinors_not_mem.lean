-- Prove2me | Theorems.hex_74.hex_86.Thm_GlobalTheory_T_exists_perm_leadingMinors_not_mem
-- name    : GlobalTheory.T.exists_perm_leadingMinors_not_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:24.239081+00:00
-- url     : https://prove2.me/theorems/7486e7c5-ce89-4232-9df6-3cef00261729
-- title:
--   T: exists perm leading Minors not mem
-- statement:
--   The T construction uses the exists perm leading Minors not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRowPermLeadingMinorsNotMemStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRowPermLeadingMinorsNotMemStatement.lean#L5-L6

import Mathlib
import Definitions.hex_e6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRowPermLeadingMinorsNotMem
import Mathlib
import Definitions.hex_c3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRowPermLeadingMinorsNotMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_perm_leadingMinors_not_mem : ∀ (R : Type) [CommRing R] (n : ℕ) (T : Matrix (Fin n) (Fin n) R) (p : Ideal R), p.IsPrime → T.det ∉ p → ∃ w : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n), ((T.submatrix w id).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ∉ p := by sorry
