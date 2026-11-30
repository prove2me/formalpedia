-- Prove2me | Theorems.hex_5a.hex_4e.Thm_GlobalTheory_Amp_Rad_middleSpaceLeviEmbedding_apply_es_row
-- name    : GlobalTheory.Amp.Rad.middleSpaceLeviEmbedding_apply_es_row
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:00:49.387546+00:00
-- url     : https://prove2.me/theorems/5a4e3635-1cb1-4663-8875-a96a7c10964b
-- title:
--   Rad: middle Space Levi Embedding apply es row
-- statement:
--   The Rad construction uses the middle Space Levi Embedding apply es row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L163-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L163-L165

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Rad
variable {k r : ℕ}
variable (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (i j : Fin (k + 1))
variable (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

theorem GlobalTheory.Amp.Rad.middleSpaceLeviEmbedding_apply_es_row (x : Fin (2 * r + k + 1)) : mEmb k r m (esI k r a) x = if esI k r a = x then 1 else 0 := by sorry
