-- Prove2me | Theorems.hex_6e.hex_7b.Thm_GlobalTheory_CMVal_ObjModel_isLatSum_int
-- name    : GlobalTheory.CMVal.ObjModel.isLatSum_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:36:14.099438+00:00
-- url     : https://prove2.me/theorems/6e7bddb3-b96d-5e06-80a5-52455f1baf29
-- title:
--   Obj Model: is Lat Sum int
-- statement:
--   The Obj Model construction uses the is Lat Sum int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L278-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L278-L309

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
variable {I : Type} [Fintype I]

theorem GlobalTheory.CMVal.ObjModel.isLatSum_int [IsTotallyComplex E] {φ : E →+* ℂ} (h : IsCMType fun _ : Unit => φ) (h2 : Module.finrank ℚ E = 2)
    (z : (𝓞 E)ˣ) {s κ : ℕ} (hz : φ (z : 𝓞 E) ^ (2 * (s + κ)) ≠ 1) :
    IsLatSum (fun _ : Unit => φ) (2 * s) (fun _ => κ) (lattice (⊤ : Ideal (OF E)) 1) 0 := by sorry
