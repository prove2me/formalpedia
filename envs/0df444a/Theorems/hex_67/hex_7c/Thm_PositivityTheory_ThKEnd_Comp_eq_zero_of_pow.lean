-- Prove2me | Theorems.hex_67.hex_7c.Thm_PositivityTheory_ThKEnd_Comp_eq_zero_of_pow
-- name    : PositivityTheory.ThKEnd.Comp.eq_zero_of_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:25.291536+00:00
-- url     : https://prove2.me/theorems/677c7339-5a57-510a-9c17-e0b5a41eeb16
-- title:
--   Comp: eq zero of pow
-- statement:
--   The Comp construction uses the eq zero of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L22-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L22-L42

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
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

theorem PositivityTheory.ThKEnd.Comp.eq_zero_of_pow {σ : Type} [Fintype σ] (f : MvPolynomial σ ℂ) :
    ∀ l : MvPolynomial σ ℂ →ₗ[ℂ] ℂ, (∀ u n, l (lin u ^ n) = 0) → l f = 0 := by sorry
