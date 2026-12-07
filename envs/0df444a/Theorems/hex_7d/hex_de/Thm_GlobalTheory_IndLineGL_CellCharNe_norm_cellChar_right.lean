-- Prove2me | Theorems.hex_7d.hex_de.Thm_GlobalTheory_IndLineGL_CellCharNe_norm_cellChar_right
-- name    : GlobalTheory.IndLineGL.CellCharNe.norm_cellChar_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:58:08.430489+00:00
-- url     : https://prove2.me/theorems/7ddee4cd-4757-5e16-967c-b051df95858b
-- title:
--   Cell Char Ne: norm cell Char right
-- statement:
--   The Cell Char Ne construction uses the norm cell Char right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellCharacterDistinct.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellCharacterDistinct.lean#L34-L43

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

theorem GlobalTheory.IndLineGL.CellCharNe.norm_cellChar_right (a a' : ℕ) (α₀ β₀ : kˣ →* ℂˣ) (hα : ∀ x, ‖((α₀ x : ℂˣ) : ℂ)‖ = 1)
    (hβ : ∀ x, ‖((β₀ x : ℂˣ) : ℂ)‖ = 1) (b : Bool → Fin 3 → ℕ) (t : kˣ) :
    ‖((cellChar k a a' α₀ β₀ b 1 t : ℂˣ) : ℂ)‖ =
      nabs k t ^ ((b false 2 : ℝ) * (((a : ℝ) - 1) / 2) + (b true 2 : ℝ) * (((a' : ℝ) - 1) / 2)) := by sorry
