-- Prove2me | Theorems.hex_ba.hex_e2.Thm_GlobalTheory_JointHarm_harmSub_mixedOp
-- name    : GlobalTheory.JointHarm.harmSub_mixedOp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:13:35.52185+00:00
-- url     : https://prove2.me/theorems/bae28e5a-2fe0-5b01-bf5c-44f8c916afa5
-- title:
--   Joint Harm: harm Sub mixed Op
-- statement:
--   The Joint Harm construction uses the harm Sub mixed Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L38-L46

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {k l n : ℕ}

theorem GlobalTheory.JointHarm.harmSub_mixedOp {z : Fin k × Fin n → σ} {y : Fin l × Fin n → σ}
    (hz : Function.Injective z) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
    (a b : Fin n) {P : MvPolynomial σ ℂ} (hP : P ∈ harmSub z y) :
    mixedOp ℂ z y a b P ∈ harmSub z y := by sorry
