-- Prove2me | Theorems.hex_5c.hex_b4.Thm_GlobalTheory_CompactHarm_rows_restrict
-- name    : GlobalTheory.CompactHarm.rows_restrict
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:35:47.926389+00:00
-- url     : https://prove2.me/theorems/5cb48944-8191-5f57-ae67-360b5e2edc59
-- title:
--   Compact Harm: rows restrict
-- statement:
--   The Compact Harm construction uses the rows restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L92-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L92-L110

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

theorem GlobalTheory.CompactHarm.rows_restrict (hp : p ≤ k) (z : Fin k × Fin m → σ) (α : Fin k → ℂ)
    (hα : ∀ c : Fin k, p ≤ c → α c = 0) (P : MvPolynomial σ ℂ)
    (hz : ∀ (c : Fin k) i, p ≤ c → z (c, i) ∉ P.vars) :
    ((∀ c c', c < c' → rowOp ℂ z c c' P = 0) ↔
      ∀ c c', c < c' → rowOp ℂ (fun w => z (Fin.castLE hp w.1, w.2)) c c' P = 0) ∧
    ((∀ c, rowOp ℂ z c c P = α c • P) ↔
      ∀ c, rowOp ℂ (fun w => z (Fin.castLE hp w.1, w.2)) c c P = α (Fin.castLE hp c) • P) := by sorry
