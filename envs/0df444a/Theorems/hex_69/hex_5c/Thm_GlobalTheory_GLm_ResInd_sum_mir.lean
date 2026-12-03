-- Prove2me | Theorems.hex_69.hex_5c.Thm_GlobalTheory_GLm_ResInd_sum_mir
-- name    : GlobalTheory.GLm.ResInd.sum_mir
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:23:57.692671+00:00
-- url     : https://prove2.me/theorems/695c9841-a0be-5ccd-951f-25fa75c527f4
-- title:
--   Res Ind: sum mir
-- statement:
--   The Res Ind construction uses the sum mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L340-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L340-L358

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.ResInd.sum_mir (k : ℕ) (f : Gn g k → ℂ) :
    (∑ x : Gn g (k + 1), if InMir (x : Mt g (k + 1)) then f (toG (tl k (x : Mt g (k + 1)))) else 0) =
      (g : ℂ) ^ k * ∑ h, f h := by sorry
