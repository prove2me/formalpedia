-- Prove2me | Theorems.hex_5d.hex_b3.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sigC_Tm
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.sigC_Tm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:17:28.09498+00:00
-- url     : https://prove2.me/theorems/5db31240-546b-5b41-a98f-f4aa7f4f90e8
-- title:
--   Energy Conv J: sig C Tm
-- statement:
--   The Energy Conv J construction uses the sig C Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LintegralThreeComap.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LintegralThreeComap.lean#L14-L19

import Mathlib
import Definitions.hex_ec.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MemOmLoc
import Definitions.hex_fa.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralThreeComap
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
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.L2.SG.RealObj.EnergyIntOm Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.RealObj.EnergyConvJ.sigC_Tm (C : Choice X θ) (τ : D.what₂.Tau) (y : Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) :
    sigB X (Qcs C τ) (Qics C τ) τ (Matrix.of (Tm C τ y)) = X.B.σ (vOf X τ) (uMat y) := by sorry
