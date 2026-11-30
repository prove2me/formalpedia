-- Prove2me | Theorems.hex_ac.hex_c9.Thm_GlobalTheory_LoopVol_measurePreserving_affine
-- name    : GlobalTheory.LoopVol.measurePreserving_affine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:26.604606+00:00
-- url     : https://prove2.me/theorems/acc94e2d-0246-5ded-a912-5741ca283e29
-- title:
--   Loop Vol: measure Preserving affine
-- statement:
--   The Loop Vol construction uses the measure Preserving affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L11-L24

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped Classical
open GlobalTheory GlobalTheory.LoopVol

theorem GlobalTheory.LoopVol.measurePreserving_affine {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.det = 1) (b : ι → ℂ) :
    MeasurePreserving (fun c : ι → ℂ => M *ᵥ c + b) volume volume := by sorry
