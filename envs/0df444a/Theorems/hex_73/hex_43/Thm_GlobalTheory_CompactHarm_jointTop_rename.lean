-- Prove2me | Theorems.hex_73.hex_43.Thm_GlobalTheory_CompactHarm_jointTop_rename
-- name    : GlobalTheory.CompactHarm.jointTop_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:18.349869+00:00
-- url     : https://prove2.me/theorems/7343f86b-af64-469b-afe2-57c51e0d7a87
-- title:
--   Compact Harm: joint Top rename
-- statement:
--   The Compact Harm construction uses the joint Top rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L77-L85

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

theorem GlobalTheory.CompactHarm.jointTop_rename (f : τ → σ) (hf : Function.Injective f) (z : Fin k × Fin m → τ)
    (y : Fin l × Fin m → τ) (κ : Fin m → ℂ) (α : Fin k → ℂ) (β : Fin l → ℂ)
    (Q : MvPolynomial τ ℂ) :
    JointTop (f ∘ z) (f ∘ y) κ α β (rename f Q) ↔ JointTop z y κ α β Q := by sorry
