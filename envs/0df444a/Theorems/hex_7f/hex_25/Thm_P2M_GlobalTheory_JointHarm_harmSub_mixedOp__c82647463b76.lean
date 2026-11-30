-- Prove2me | Theorems.hex_7f.hex_25.Thm_P2M_GlobalTheory_JointHarm_harmSub_mixedOp__c82647463b76
-- name    : P2M_GlobalTheory_JointHarm_harmSub_mixedOp__c82647463b76
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:56.574444+00:00
-- url     : https://prove2.me/theorems/7f25b6ac-6609-5d6e-96ad-752e5513cc1e
-- title:
--   P2 M Global Theory Joint Harm harm Sub mixed Op  c82647463b76: P2 M Global Theory Joint Harm harm Sub mixed Op  c82647463b76
-- statement:
--   The P2 M Global Theory Joint Harm harm Sub mixed Op  c82647463b76 construction uses the P2 M Global Theory Joint Harm harm Sub mixed Op  c82647463b76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L48-L56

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

theorem P2M_GlobalTheory_JointHarm_harmSub_mixedOp__c82647463b76 {z : Fin k × Fin n → σ} {y : Fin l × Fin n → σ} {k' l' n' : ℕ}
    {z' : Fin k' × Fin n' → σ} {y' : Fin l' × Fin n' → σ}
    (h1 : ∀ u w, z u ≠ z' w) (h2 : ∀ u w, z u ≠ y' w) (h3 : ∀ u w, y u ≠ z' w)
    (h4 : ∀ u w, y u ≠ y' w)
    (a b : Fin n') {P : MvPolynomial σ ℂ} (hP : P ∈ harmSub z y) :
    mixedOp ℂ z' y' a b P ∈ harmSub z y := by sorry

alias «GlobalTheory».«JointHarm».«harmSub_mixedOp'» := P2M_GlobalTheory_JointHarm_harmSub_mixedOp__c82647463b76
