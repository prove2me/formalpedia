-- Prove2me | Theorems.hex_be.hex_83.Thm_GlobalTheory_FinGL_LeviChar_character_eq_prod_blocks
-- name    : GlobalTheory.FinGL.LeviChar.character_eq_prod_blocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:43.52687+00:00
-- url     : https://prove2.me/theorems/be8307e1-600c-5197-9acf-430af00eb674
-- title:
--   Levi Char: character eq prod blocks
-- statement:
--   The Levi Char construction uses the character eq prod blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularPrimitiveCharacters.lean#L184-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockTriangularPrimitiveCharacters.lean#L184-L206

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_0a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingSelfIrreducibleAlgClos
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsStandardUnipotentRadicalBijOnNilradicalStatement
import Definitions.hex_6d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveExtendZeroOfSumUnipotentRadical
import Definitions.hex_10.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterOfProductStatement
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularPrimitiveCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI Formalism.L2.DIV GlobalTheory.FinGL
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviChar
variable {F : Type} [Field F] {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FinGL.LeviChar.character_eq_prod_blocks : ∀ (F : Type) [Field F] [Finite F] (r : ℕ) (b : Fin r → ℕ) (n : ℕ) (σ : Representation ℂ (blockTri (κ := F) b) (Fin n → ℂ)), IsCuspDatum b σ → ∃ χ : ∀ c : ℕ, GL (Fin (Fintype.card {a : Fin r // b a = c})) F → ℂ, (∀ c ∈ Finset.univ.image b, IsIrrChar ℂ ℂ (χ c) ∧ IsPrimitive (extZero (χ c))) ∧ ∀ (p : blockTri (κ := F) b) (x : ∀ c : ℕ, GL (Fin (Fintype.card {a : Fin r // b a = c})) F), (∀ c, (x c : Matrix _ _ F) = Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (blkMat b c p)) → σ.character p = ∏ c ∈ Finset.univ.image b, χ c (x c) := by sorry
