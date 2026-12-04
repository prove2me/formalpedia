-- Prove2me | Theorems.hex_79.hex_25.Thm_GlobalTheory_LaplaceChar_exists_mul_eq_mul_diagonal
-- name    : GlobalTheory.LaplaceChar.exists_mul_eq_mul_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:00:48.104879+00:00
-- url     : https://prove2.me/theorems/79252cb6-c87d-5236-a351-4bac95c135e1
-- title:
--   Laplace Char: exists mul eq mul diagonal
-- statement:
--   The Laplace Char construction uses the exists mul eq mul diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLaplaceFactorisation.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLaplaceFactorisation.lean#L18-L27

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

theorem GlobalTheory.LaplaceChar.exists_mul_eq_mul_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ)
    (ht : Function.Injective t) (hA : A.charpoly = ∏ i, (X - C (t i))) :
    ∃ P : GL (Fin n) ℂ, A * (P : Matrix (Fin n) (Fin n) ℂ) = (P : Matrix (Fin n) (Fin n) ℂ) * diagonal t := by sorry
