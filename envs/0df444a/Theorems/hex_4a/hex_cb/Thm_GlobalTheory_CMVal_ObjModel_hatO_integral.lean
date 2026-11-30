-- Prove2me | Theorems.hex_4a.hex_cb.Thm_GlobalTheory_CMVal_ObjModel_hatO_integral
-- name    : GlobalTheory.CMVal.ObjModel.hatO_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:15:39.080219+00:00
-- url     : https://prove2.me/theorems/4acb7e33-e567-4851-898f-7934f69c9c21
-- title:
--   Obj Model: hat O integral
-- statement:
--   The Obj Model construction uses the hat O integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L56-L69

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.ObjModel.hatO_integral {c : Ideal (OF E)} {y : Af E} (hy : y ∈ hatO c) (v : HeightOneSpectrum (𝓞 E)) :
    Valued.v (y v) ≤ 1 := by sorry
