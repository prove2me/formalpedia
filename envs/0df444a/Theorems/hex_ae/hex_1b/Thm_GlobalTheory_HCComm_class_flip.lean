-- Prove2me | Theorems.hex_ae.hex_1b.Thm_GlobalTheory_HCComm_class_flip
-- name    : GlobalTheory.HCComm.class_flip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:29:40.691737+00:00
-- url     : https://prove2.me/theorems/ae1b449e-c049-4db2-8dde-af93eb2f3f3c
-- title:
--   HCComm: class flip
-- statement:
--   The HCComm construction uses the class flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlipSimilar.lean#L91-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlipSimilar.lean#L91-L111

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlipSimilar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCComm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.HCComm.class_flip {n : ℕ} {α : Gn g n → ℂ} (hα : IsClass α) (M : Mt g n) :
    α (toG (flip M)) = α (toG M) := by sorry
