-- Prove2me | Theorems.hex_99.hex_58.Thm_GlobalTheory_TorCls_form_mul_inv
-- name    : GlobalTheory.TorCls.form_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:43.935189+00:00
-- url     : https://prove2.me/theorems/99589879-3015-533f-97d7-cddb6f2d875c
-- title:
--   Tor Cls: form mul inv
-- statement:
--   The Tor Cls construction uses the form mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormGroupToPadicPointsDegreeOneEqUnitaryPoints.lean#L51-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormGroupToPadicPointsDegreeOneEqUnitaryPoints.lean#L51-L79

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TorCls
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorCls.form_mul_inv {D : Type} [Ring D] [Algebra ℚ D] (σ : D →+* Dᵐᵒᵖ) (β : D) (a e : Dˣ) (α η : ℚˣ)
    (ha : (a : D) * β * (σ a).unop = algebraMap ℚ D α * β) (he : (e : D) * β * (σ e).unop = algebraMap ℚ D η * β) :
    ((a * e⁻¹ : Dˣ) : D) * β * (σ ((a * e⁻¹ : Dˣ) : D)).unop = algebraMap ℚ D ((α * η⁻¹ : ℚˣ) : ℚ) * β := by sorry
