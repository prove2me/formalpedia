-- Prove2me | Theorems.hex_a2.hex_5a.Thm_GlobalTheory_T_heckeStableCongruence_conj_diamondMatrix
-- name    : GlobalTheory.T.heckeStableCongruence_conj_diamondMatrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:23:26.080233+00:00
-- url     : https://prove2.me/theorems/a25aba4c-f94c-5484-97ee-51bfe1ae157d
-- title:
--   T: hecke Stable Congruence conj diamond Matrix
-- statement:
--   The T construction uses the hecke Stable Congruence conj diamond Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeStableCongruenceConjDiamondMatrixStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeStableCongruenceConjDiamondMatrixStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrix
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.StabHecke
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeStableCongruence_conj_diamondMatrix : ∀ (N l d : ℕ) (σ : SL(2, ℤ)) (r : Matrix (Fin 2) (Fin 2) ℤ), IsDiam N l d σ → PP N l r → PP N l ((σ : Matrix (Fin 2) (Fin 2) ℤ) * r * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by sorry
