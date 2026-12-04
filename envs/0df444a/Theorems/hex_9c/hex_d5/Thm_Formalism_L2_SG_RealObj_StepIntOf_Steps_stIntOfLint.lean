-- Prove2me | Theorems.hex_9c.hex_d5.Thm_Formalism_L2_SG_RealObj_StepIntOf_Steps_stIntOfLint
-- name    : Formalism.L2.SG.RealObj.StepIntOf.Steps.stIntOfLint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:49.723374+00:00
-- url     : https://prove2.me/theorems/9cd53350-a5b2-5cbf-b727-f06a1b3a0694
-- title:
--   Steps: st Int Of Lint
-- statement:
--   The Steps construction uses the st Int Of Lint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepIntOf.lean#L84-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepIntOf.lean#L84-L101

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_1f.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepIntOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay Formalism.L2.SG.WuDecayPf
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.StepIntOf Formalism.L2.SG.RealObj.StepIntOf.Steps
open Formalism.L2.SG.RealObj.StepIntOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.RealObj.StepIntOf.Steps.stIntOfLint : StIntOfLint := by sorry
