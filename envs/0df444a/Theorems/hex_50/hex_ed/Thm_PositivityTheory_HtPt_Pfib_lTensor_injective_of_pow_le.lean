-- Prove2me | Theorems.hex_50.hex_ed.Thm_PositivityTheory_HtPt_Pfib_lTensor_injective_of_pow_le
-- name    : PositivityTheory.HtPt.Pfib.lTensor_injective_of_pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:39:51.014227+00:00
-- url     : https://prove2.me/theorems/50edb678-9ccb-4b6e-a9c8-2f37b56f313d
-- title:
--   Pfib: l Tensor injective of pow le
-- statement:
--   The Pfib construction uses the l Tensor injective of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PfibRing.lean#L104-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PfibRing.lean#L104-L159

import Mathlib
import Definitions.hex_f5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqBotOfFlatQuotientOfMapMaximalIdeal
import Definitions.hex_60.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PfibRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct LinearMap IsLocalRing
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pfib
open GlobalTheory.LocalFlat
variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

theorem PositivityTheory.HtPt.Pfib.lTensor_injective_of_pow_le [IsNoetherianRing A] {I : Ideal A} (hrel : RelationsLift I M)
    (hI : Function.Injective (I.subtype.lTensor M)) (n : ℕ) (J : Ideal A) (hJ : I ^ n ≤ J) :
    Function.Injective (J.subtype.lTensor M) := by sorry
