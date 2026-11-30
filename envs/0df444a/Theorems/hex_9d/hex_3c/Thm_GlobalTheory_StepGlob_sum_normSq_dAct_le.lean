-- Prove2me | Theorems.hex_9d.hex_3c.Thm_GlobalTheory_StepGlob_sum_normSq_dAct_le
-- name    : GlobalTheory.StepGlob.sum_normSq_dAct_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:11:25.758151+00:00
-- url     : https://prove2.me/theorems/9d3c838b-8520-57e5-8d7b-c79086f27046
-- title:
--   Step Glob: sum norm Sq d Act le
-- statement:
--   The Step Glob construction uses the sum norm Sq d Act le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentiableAtOrbit.lean#L221-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentiableAtOrbit.lean#L221-L235

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_3d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousMultilinearMapOfInnerProd
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormSqTensUpdate
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtOrbitTens
import Definitions.hex_15.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepSpacePropsOfDiff
import Definitions.hex_48.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VPSubOfLocalBound
import Definitions.hex_00.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentiableAtOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace (stepSpace IsDiffVec IsONFamily stepConst)
noncomputable section
open GlobalTheory GlobalTheory.StepGlob
variable (B : RowsAut)
variable {B} (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v))
  (hd : ∀ v P, ∀ w ∈ stepSpace (B.I.ε v) (B.lam v) (B.σ v) P, IsDiffVec (B.I.ε v) (B.σ v) w)
include hU hd

theorem GlobalTheory.StepGlob.sum_normSq_dAct_le {P m : ℕ} (v : InfinitePlace B.I.F) (E : Fin m → gLie (B.I.ε v)) (β : ℝ)
    (hβ : ∀ y ∈ stepSpace (B.I.ε v) (B.lam v) (B.σ v) P,
      ∑ i, ‖GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace.dAct (B.σ v) (E i).1 y‖ ^ 2 ≤ β * ‖y‖ ^ 2)
    {w : B.Hs} (hw : w ∈ VP B P) : ∑ i, ‖dAct B (atPlace B v (E i)) w‖ ^ 2 ≤ β * ‖w‖ ^ 2 := by sorry
