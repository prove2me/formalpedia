-- Prove2me | Theorems.hex_82.hex_69.Thm_GlobalTheory_Ex_AdicNormSum_hasSum_of_sumI
-- name    : GlobalTheory.Ex.AdicNormSum.hasSum_of_sumI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:32.94844+00:00
-- url     : https://prove2.me/theorems/8269c157-a500-5413-8ce8-caabec60737b
-- title:
--   Adic Norm Sum: has Sum of sum I
-- statement:
--   The Adic Norm Sum construction uses the has Sum of sum I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HasSumOfAdicSumUnitBallExtension.lean#L23-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HasSumOfAdicSumUnitBallExtension.lean#L23-L65

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_8f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumOfAdicSumUnitBallExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.AdicNormSum

theorem GlobalTheory.Ex.AdicNormSum.hasSum_of_sumI {R : Type} [CommRing R] (I : Ideal R) (hI : I.FG) {C : Type} [NormedField C] [IsUltrametricDist C]
    [Module R C] (φ : R →+* C) (hφ : ∀ (a : R) (y : C), a • y = φ a * y) (h1 : ∀ a, ‖φ a‖ ≤ 1)
    (h2 : ∀ a ∈ I, ‖φ a‖ < 1) {Ix : Type} {x : Ix → C} {s : C} (h : GlobalTheory.UT.SumI I x s) : HasSum x s := by sorry
