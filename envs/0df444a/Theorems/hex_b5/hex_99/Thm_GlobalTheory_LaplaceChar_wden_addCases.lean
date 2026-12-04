-- Prove2me | Theorems.hex_b5.hex_99.Thm_GlobalTheory_LaplaceChar_wden_addCases
-- name    : GlobalTheory.LaplaceChar.wden_addCases
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:43:10.772842+00:00
-- url     : https://prove2.me/theorems/b599ca19-8203-584f-b608-744b1b57ae3a
-- title:
--   Laplace Char: wden add Cases
-- statement:
--   The Laplace Char construction uses the wden add Cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLaplaceFactorisation.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLaplaceFactorisation.lean#L72-L84

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_77.hex_8a.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Branch
import Definitions.hex_a0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeylNumeratorLaplace
import Definitions.hex_98.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjSubMulNegMulOfNormOne
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjDiagonal
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LaplaceChar
open ReciprocityTheory.ChartRestriction.TR.Weyl

theorem GlobalTheory.LaplaceChar.wden_addCases (a b : ℕ) (α : Fin a → ℂ) (β : Fin b → ℂ) :
    wden (a + b) (Fin.addCases α β) = wden a α * wden b β * ∏ i, ∏ j, (α i - β j) := by sorry
