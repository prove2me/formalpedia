-- Prove2me | Theorems.hex_aa.hex_05.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_MPF_adjugate
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.MPF_adjugate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:06:25.257429+00:00
-- url     : https://prove2.me/theorems/aa0522bf-3fe4-5df4-aab1-a72606012e95
-- title:
--   Nilradical Hermitian Frames: MPF adjugate
-- statement:
--   The Nilradical Hermitian Frames construction uses the MPF adjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/MPFConjTranspose.lean#L91-L94

import Mathlib
import Definitions.hex_43.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_VolumeZeroFintype
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
variable {ι : Type*}
variable {α β γ : Type*}

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.MPF_adjugate [Fintype α] [DecidableEq α] {M : (ι → ℝ) → Matrix α α ℂ} (hM : MPF M) :
    MPF (fun y => (M y).adjugate) := by sorry
