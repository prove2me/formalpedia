-- Prove2me | Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
-- name    : GlobalTheory.Amp.Rad.pEl_ww
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:50:51.166662+00:00
-- url     : https://prove2.me/theorems/691f366f-3e56-46ec-b9c8-e62a446a490f
-- title:
--   Rad: p El ww
-- statement:
--   The Rad construction uses the p El ww property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L95-L98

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

theorem GlobalTheory.Amp.Rad.pEl_ww : pEl k r B S (wI k r i) (wI k r j) = if i = j then 1 else 0 := by sorry
