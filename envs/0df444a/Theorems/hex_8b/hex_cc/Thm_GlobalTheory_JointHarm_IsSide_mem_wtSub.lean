-- Prove2me | Theorems.hex_8b.hex_cc.Thm_GlobalTheory_JointHarm_IsSide_mem_wtSub
-- name    : GlobalTheory.JointHarm.IsSide.mem_wtSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:31:41.941841+00:00
-- url     : https://prove2.me/theorems/8bcc1c48-e10e-4644-9069-eea489d86989
-- title:
--   Is Side: mem wt Sub
-- statement:
--   The Is Side construction uses the mem wt Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L201-L207

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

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
variable {σ : Type} {p q r s : ℕ}
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he
variable {act : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}

theorem GlobalTheory.JointHarm.IsSide.mem_wtSub (h : IsSide e act) (μ : Ix p q → ℚ) (P : MvPolynomial σ ℂ) :
    P ∈ wtSub act μ ↔
      (∀ a, mixedOp ℂ (zA e) (zB e) a a P = (shiftNu (cPair r s) μ (.inl a) : ℂ) • P) ∧
      ∀ a, mixedOp ℂ (zC e) (zD e) a a P = (shiftNu (cPair r s) μ (.inr a) : ℂ) • P := by sorry
