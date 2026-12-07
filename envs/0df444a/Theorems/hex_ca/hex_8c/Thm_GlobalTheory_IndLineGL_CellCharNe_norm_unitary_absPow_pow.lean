-- Prove2me | Theorems.hex_ca.hex_8c.Thm_GlobalTheory_IndLineGL_CellCharNe_norm_unitary_absPow_pow
-- name    : GlobalTheory.IndLineGL.CellCharNe.norm_unitary_absPow_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:30.364853+00:00
-- url     : https://prove2.me/theorems/ca8c13b6-5c18-5997-88f2-b5671e7e1aeb
-- title:
--   Cell Char Ne: norm unitary abs Pow pow
-- statement:
--   The Cell Char Ne construction uses the norm unitary abs Pow pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellCharacterDistinct.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellCharacterDistinct.lean#L17-L21

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_23.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellCharNe
open GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.CellCharNe.norm_unitary_absPow_pow (χ : kˣ →* ℂˣ) (hχ : ∀ x, ‖((χ x : ℂˣ) : ℂ)‖ = 1) (s : ℝ) (n : ℕ) (t : kˣ) :
    ‖((((χ * absPow k (s : ℂ)) t ^ n : ℂˣ)) : ℂ)‖ = nabs k t ^ ((n : ℝ) * s) := by sorry
