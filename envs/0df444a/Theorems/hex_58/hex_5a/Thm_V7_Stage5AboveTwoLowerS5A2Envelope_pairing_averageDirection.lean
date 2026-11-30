-- Prove2me | Theorems.hex_58.hex_5a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_pairing_averageDirection
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.pairing_averageDirection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:15:56.770644+00:00
-- url     : https://prove2.me/theorems/585ae10b-f9a1-424b-a846-86de52bb3fc0
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: pairing average Direction
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the pairing average Direction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L129-L164
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L129-L164

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.pairing_averageDirection (data : LowerCompletionData p d T)
    (hsteps : ∀ t < T, ∀ s < t, data.sigma s ≠ data.sigma t)
    (hT : 1 ≤ T) (x : Point d) :
    O3.pairing (averageDirection data) x =
      (1 / T) * (Finset.range T).sum
        (fun i => data.xi i * x (data.sigma i)) := by sorry
