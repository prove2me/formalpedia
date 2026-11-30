-- Prove2me | Theorems.hex_5e.hex_a5.Thm_GlobalTheory_Amp_Iwa_UH_inv
-- name    : GlobalTheory.Amp.Iwa.UH_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:00.433145+00:00
-- url     : https://prove2.me/theorems/5ea5ea82-993a-5644-9e47-0bb5d0c6597e
-- title:
--   Iwa: UH inv
-- statement:
--   The Iwa construction uses the UH inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionIsotropicFlag.lean#L124-L130

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Iwa
open Rad
variable {k r : ℕ}

theorem GlobalTheory.Amp.Iwa.UH_inv {n : ℕ} {H a : Matrix (Fin n) (Fin n) ℂ} (hH : H * H = 1) (ha : a ∈ UH H) : a⁻¹ ∈ UH H := by sorry
