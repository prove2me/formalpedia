-- Prove2me | Theorems.hex_84.hex_48.Thm_GlobalTheory_CompactHarm_exists_support_length
-- name    : GlobalTheory.CompactHarm.exists_support_length
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:35:48.59309+00:00
-- url     : https://prove2.me/theorems/844849cb-e45a-4b53-a18d-fddbe1e7dc44
-- title:
--   Compact Harm: exists support length
-- statement:
--   The Compact Harm construction uses the exists support length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L380-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L380-L393

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}

theorem GlobalTheory.CompactHarm.exists_support_length (a : Fin k → ℕ) (ha : Antitone a) :
    ∃ p ≤ k, ∀ c : Fin k, 0 < a c ↔ (c : ℕ) < p := by sorry
