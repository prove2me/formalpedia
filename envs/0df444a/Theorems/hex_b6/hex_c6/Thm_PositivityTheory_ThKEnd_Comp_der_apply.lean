-- Prove2me | Theorems.hex_b6.hex_c6.Thm_PositivityTheory_ThKEnd_Comp_der_apply
-- name    : PositivityTheory.ThKEnd.Comp.der_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:45:34.675843+00:00
-- url     : https://prove2.me/theorems/b6c6c467-0e05-535a-9ed6-1a3551d7972e
-- title:
--   Comp: der apply
-- statement:
--   The Comp construction uses the der apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L48-L55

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

theorem PositivityTheory.ThKEnd.Comp.der_apply (p : C → Bool) (v w : I → ℂ) (f : MvPolynomial (I × C) ℂ) : der p v w f =
    ∑ a, ∑ b, ∑ c, (v a * w b) • (if p c then X (a, c) * pderiv (b, c) f else -(X (b, c) * pderiv (a, c) f)) := by sorry
