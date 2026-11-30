-- Prove2me | Theorems.hex_b9.hex_94.Thm_GlobalTheory_GLm_Stages_extendMatrixByIdentityAlongIndices_mul
-- name    : GlobalTheory.GLm.Stages.extendMatrixByIdentityAlongIndices_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:41:28.212138+00:00
-- url     : https://prove2.me/theorems/b994bda0-9b86-53d1-9cae-42d3771ee379
-- title:
--   Stages: extend Matrix By Identity Along Indices mul
-- statement:
--   The Stages construction uses the extend Matrix By Identity Along Indices mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L131-L134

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

theorem GlobalTheory.GLm.Stages.extendMatrixByIdentityAlongIndices_mul {m : ℕ} (M N : Mt g m) : ext1 M * ext1 N = ext1 (M * N) := by sorry
