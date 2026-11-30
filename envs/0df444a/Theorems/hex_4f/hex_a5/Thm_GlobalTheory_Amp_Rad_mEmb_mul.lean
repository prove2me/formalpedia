-- Prove2me | Theorems.hex_4f.hex_a5.Thm_GlobalTheory_Amp_Rad_mEmb_mul
-- name    : GlobalTheory.Amp.Rad.mEmb_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:16:26.781049+00:00
-- url     : https://prove2.me/theorems/4fa5bdbd-c027-4510-afc9-27593653b8e8
-- title:
--   Rad: m Emb mul
-- statement:
--   The Rad construction uses the m Emb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L246-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L246-L252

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

theorem GlobalTheory.Amp.Rad.mEmb_mul (m m' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    mEmb k r m * mEmb k r m' = mEmb k r (m * m') := by sorry
