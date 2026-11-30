-- Prove2me | Theorems.hex_80.hex_31.Thm_GlobalTheory_LoopVol_det_two_sided
-- name    : GlobalTheory.LoopVol.det_two_sided
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:26.548771+00:00
-- url     : https://prove2.me/theorems/8031d750-c992-54ca-a316-acab31cb7ecc
-- title:
--   Loop Vol: det two sided
-- statement:
--   The Loop Vol construction uses the det two sided property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingAffine.lean#L48-L68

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
variable {N : ℕ}

theorem GlobalTheory.LoopVol.det_two_sided (R : Finset (Fin N × Fin N)) (a b : Matrix (Fin N) (Fin N) ℂ) (ha : IsUpUni a)
    (hb : IsUpUni b) : (Matrix.of fun q q' : R => a q.1.1 q'.1.1 * b q'.1.2 q.1.2).det = 1 := by sorry
