-- Prove2me | Theorems.hex_4e.hex_72.Thm_GlobalTheory_CompactHarm_rows_add_le
-- name    : GlobalTheory.CompactHarm.rows_add_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:02.848557+00:00
-- url     : https://prove2.me/theorems/4e72f8df-5885-480e-b682-31cf1140afaf
-- title:
--   Compact Harm: rows add le
-- statement:
--   The Compact Harm construction uses the rows add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L283-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L283-L378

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

theorem GlobalTheory.CompactHarm.rows_add_le (z : Fin p × Fin m → σ) (hz : Function.Injective z)
    (y : Fin q × Fin m → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
    (a : Fin p → ℕ) (b : Fin q → ℕ) (ha : Antitone a) (hb : Antitone b)
    (ha0 : ∀ c, 0 < a c) (hb0 : ∀ c, 0 < b c) (κ : Fin m → ℤ) (hκ : Antitone κ)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0)
    (hJ : JointTop z y (fun i => κ i) (fun c => a c) (fun d => b d) P) :
    p + q ≤ m ∧ κ = mixedWeight m a b := by sorry
