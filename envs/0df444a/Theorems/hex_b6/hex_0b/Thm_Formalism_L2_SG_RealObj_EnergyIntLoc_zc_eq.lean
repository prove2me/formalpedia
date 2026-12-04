-- Prove2me | Theorems.hex_b6.hex_0b.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_zc_eq
-- name    : Formalism.L2.SG.RealObj.EnergyIntLoc.zc_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:55:31.009146+00:00
-- url     : https://prove2.me/theorems/b60b5aa7-3712-5e98-9188-4ecaf289da21
-- title:
--   Energy Int Loc: zc eq
-- statement:
--   The Energy Int Loc construction uses the zc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyIntLoc.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyIntLoc.lean#L38-L49

import Mathlib
import Definitions.hex_a5.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInt
import Definitions.hex_3f.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntOm
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ConjEApply
import Definitions.hex_13.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntQ
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_8e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarOnSkOfB
import Definitions.hex_0a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntLoc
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
open Formalism.L2.SG.RealObj.EnergyIntTor
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntLoc
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.RealObj.EnergyIntLoc.zc_eq (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    Qics C τ *ᵥ rv X.B.I (vOf X τ) (X.zR u) = zB X (C.Qi τ) u τ := by sorry
