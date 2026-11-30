-- Prove2me | Theorems.hex_79.hex_48.Thm_GlobalTheory_CompactHarm_exists_unique_base
-- name    : GlobalTheory.CompactHarm.exists_unique_base
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:35:35.365538+00:00
-- url     : https://prove2.me/theorems/79488d05-de95-5474-92fa-034d10ef24ca
-- title:
--   Compact Harm: exists unique base
-- statement:
--   The Compact Harm construction uses the exists unique base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L142-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L142-L196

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

theorem GlobalTheory.CompactHarm.exists_unique_base (h : p + q ≤ m) (a : Fin p → ℕ) (b : Fin q → ℕ) (ha : Antitone a)
    (hb : Antitone b) :
    ∃ Q₀ : Poly ℂ Unit p q (Fin m), Q₀ ≠ 0 ∧
      JointTop (fun w => xVar () w.1 w.2) (fun w => yVar () w.1 w.2)
        (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) Q₀ ∧
      ∀ Q, JointTop (fun w => xVar () w.1 w.2) (fun w => yVar () w.1 w.2)
        (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) Q →
        ∃ r : ℂ, Q = r • Q₀ := by sorry
