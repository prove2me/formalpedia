-- Prove2me | Theorems.hex_73.hex_a6.Thm_GlobalTheory_T_isCharacterOfFDRep_mem_cyclotomic_adjoin
-- name    : GlobalTheory.T.isCharacterOfFDRep_mem_cyclotomic_adjoin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:02:14.648451+00:00
-- url     : https://prove2.me/theorems/73a643af-e07e-5935-a67b-7f29d4cd5b5d
-- title:
--   T: is Character Of FDRep mem cyclotomic adjoin
-- statement:
--   The T construction uses the is Character Of FDRep mem cyclotomic adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharacterOfFDRepMemCyclotomicAdjoinStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharacterOfFDRepMemCyclotomicAdjoinStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepMemCyclotomicAdjoin
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_4a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepMemCyclotomicAdjoinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCharacterOfFDRep_mem_cyclotomic_adjoin : ∀ (G : Type) [Group G] [Fintype G] (χ : G → ℂ) (N : ℕ), 0 < N → Nat.card G ∣ N → IsChar χ → ∀ x, χ x ∈ IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))} := by sorry
