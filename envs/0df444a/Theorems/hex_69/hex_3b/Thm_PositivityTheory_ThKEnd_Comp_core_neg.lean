-- Prove2me | Theorems.hex_69.hex_3b.Thm_PositivityTheory_ThKEnd_Comp_core_neg
-- name    : PositivityTheory.ThKEnd.Comp.core_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:35.265512+00:00
-- url     : https://prove2.me/theorems/693bf3c6-46a2-502c-9570-f4254fc44040
-- title:
--   Comp: core neg
-- statement:
--   The Comp construction uses the core neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L124-L129

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open MvPolynomial Formalism.BasicNotions.TH
open scoped Classical Matrix
variable {I C : Type} [Fintype I] [Fintype C]

theorem PositivityTheory.ThKEnd.Comp.core_neg (p : C → Bool) (S : I → Prop) (k : ℝ) (hk : k < 0) (hc : Nat.card {c // !p c} < Nat.card {a // S a})
    (l : MvPolynomial (I × C) ℂ →ₗ[ℂ] ℂ)
    (h : ∀ v w : I → ℂ, (∀ a, ¬ S a → v a = 0 ∧ w a = 0) → ∑ a, v a * w a = 1 → ∀ f, l (der p v w f) = k * l f) : l = 0 := by sorry
