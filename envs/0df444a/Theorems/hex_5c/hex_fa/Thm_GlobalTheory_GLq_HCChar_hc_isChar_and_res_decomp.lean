-- Prove2me | Theorems.hex_5c.hex_fa.Thm_GlobalTheory_GLq_HCChar_hc_isChar_and_res_decomp
-- name    : GlobalTheory.GLq.HCChar.hc_isChar_and_res_decomp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:39:13.2874+00:00
-- url     : https://prove2.me/theorems/5cfa3984-1ac2-5847-b4af-d1d83845393e
-- title:
--   HCChar: hc is Char and res decomp
-- statement:
--   The HCChar construction uses the hc is Char and res decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionCharacterRestrictionDecomp.lean#L58-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionCharacterRestrictionDecomp.lean#L58-L134

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharIffCoord
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharTraceOfMul
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsListProdStatement
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMul
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HCChar

theorem GlobalTheory.GLq.HCChar.hc_isChar_and_res_decomp : ∀ (g : ℕ) [Fact g.Prime] (a b n : ℕ), n = a + b →
    (∀ (α : Gn g a → ℂ) (β : Gn g b → ℂ), IsChar α → IsChar β → IsChar (hc a b α β n)) ∧
    ∀ χ : Gn g n → ℂ, IsChar χ → ∃ L : List ((Gn g a → ℂ) × (Gn g b → ℂ)),
      (∀ p ∈ L, IsIrr p.1 ∧ IsIrr p.2) ∧ ∀ x y, res a b χ x y = (L.map fun p => p.1 x * p.2 y).sum := by sorry
