-- Prove2me | Theorems.hex_69.hex_2e.Thm_GlobalTheory_T_modulus_character_at_position_element
-- name    : GlobalTheory.T.modulus_character_at_position_element
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:05:01.884256+00:00
-- url     : https://prove2.me/theorems/692e01a4-b952-5b9a-bee6-675cdb63fbde
-- title:
--   T: modulus character at position element
-- statement:
--   The T construction uses the modulus character at position element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusCharacterAtSlotElementStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusCharacterAtSlotElementStatement.lean#L9-L13

import Mathlib
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterAtBlockElement
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterAtSlotElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modulus_character_at_position_element : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n i : ℕ), i + 1 ≤ n → ∀ (ϖ : kˣ),
      ((deltaHalf k (fun j : Fin (i + 2) => Fin (blockSizes₂ n i j)) (blockScalar₂ k n i ϖ) : ℂˣ) : ℂ) =
        ((nabs k ϖ ^ (((n : ℝ) - 1) / 2 - (i : ℝ)) : ℝ) : ℂ) := by sorry
