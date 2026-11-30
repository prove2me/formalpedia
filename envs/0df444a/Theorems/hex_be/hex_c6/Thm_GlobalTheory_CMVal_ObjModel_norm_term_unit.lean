-- Prove2me | Theorems.hex_be.hex_c6.Thm_GlobalTheory_CMVal_ObjModel_norm_term_unit
-- name    : GlobalTheory.CMVal.ObjModel.norm_term_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:36:21.698211+00:00
-- url     : https://prove2.me/theorems/bec6bb8f-2a02-5987-b2c0-a3350280fe4a
-- title:
--   Obj Model: norm term unit
-- statement:
--   The Obj Model construction uses the norm term unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L259-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L259-L267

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

theorem GlobalTheory.CMVal.ObjModel.norm_term_unit (φ : E →+* ℂ) (k κ : ℕ) (σ : ℂ) {x : E} (hx : x ≠ 0) :
    ‖term (fun _ : Unit => φ) k (fun _ => κ) σ x‖ = ‖φ x‖ ^ (-(k : ℝ) - 2 * σ.re) := by sorry
