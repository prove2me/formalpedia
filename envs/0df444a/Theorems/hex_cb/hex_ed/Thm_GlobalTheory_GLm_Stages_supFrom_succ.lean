-- Prove2me | Theorems.hex_cb.hex_ed.Thm_GlobalTheory_GLm_Stages_supFrom_succ
-- name    : GlobalTheory.GLm.Stages.supFrom_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:41:21.013386+00:00
-- url     : https://prove2.me/theorems/cbed09f3-f0f7-5db7-8054-84f42377abf0
-- title:
--   Stages: sup From succ
-- statement:
--   The Stages construction uses the sup From succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L172-L180

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.Stages.supFrom_succ {i m : ℕ} (h : i < m) (A : Mt g (m + 1)) :
    supFrom i A = supFrom i (tl m A) + entN A (m - 1) m := by sorry
