-- Prove2me | Theorems.hex_81.hex_8f.Thm_GlobalTheory_Amp_Rad_eI_ne_wI
-- name    : GlobalTheory.Amp.Rad.eI_ne_wI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:53:47.237187+00:00
-- url     : https://prove2.me/theorems/818f6788-5cf0-5dca-9d68-c73556f2e123
-- title:
--   Rad: e I ne w I
-- statement:
--   The Rad construction uses the e I ne w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L30-L32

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

theorem GlobalTheory.Amp.Rad.eI_ne_wI (a : Fin r) (b : Fin (k + 1)) : eI k r a ≠ wI k r b := by sorry
