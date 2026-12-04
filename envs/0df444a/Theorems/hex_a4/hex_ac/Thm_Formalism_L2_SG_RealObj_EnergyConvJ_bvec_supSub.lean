-- Prove2me | Theorems.hex_a4.hex_ac.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_bvec_supSub
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.bvec_supSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:26:38.072477+00:00
-- url     : https://prove2.me/theorems/a4aceb32-e317-5125-8d0e-913a4010c4cd
-- title:
--   Energy Conv J: bvec sup Sub
-- statement:
--   The Energy Conv J construction uses the bvec sup Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L183-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L183-L192

import Mathlib
import Definitions.hex_45.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurableSetNotUH
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_0c.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SsetOfSloc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.RealObj.EnergyConvJ.bvec_supSub (a : ℕ) (b : Fin D.R.rS) (hb : b.val < a) :
    bvec (eI D.R.k D.R.rS b) ∈ Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.supSub D.R.k D.R.rS a := by sorry
