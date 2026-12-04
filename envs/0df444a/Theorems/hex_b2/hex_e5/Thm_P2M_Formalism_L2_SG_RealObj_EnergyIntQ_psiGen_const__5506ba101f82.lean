-- Prove2me | Theorems.hex_b2.hex_e5.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntQ_psiGen_const__5506ba101f82
-- name    : P2M_Formalism_L2_SG_RealObj_EnergyIntQ_psiGen_const__5506ba101f82
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:42:58.046503+00:00
-- url     : https://prove2.me/theorems/b2e5d9d7-c89e-5cd3-9223-b94e2f911177
-- title:
--   P2 M Formalism L2 SG Real Obj Energy Int Q psi Gen const  5506ba101f82: P2 M Formalism L2 SG Real Obj Energy Int Q psi Gen const  5506ba101f82
-- statement:
--   The P2 M Formalism L2 SG Real Obj Energy Int Q psi Gen const  5506ba101f82 construction uses the P2 M Formalism L2 SG Real Obj Energy Int Q psi Gen const  5506ba101f82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyIntQ.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyIntQ.lean#L17-L21

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Definitions.hex_3f.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselFunctionalOfSigmaContinuity
import Definitions.hex_cb.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothAdd
import Definitions.hex_13.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntQ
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
open Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntQ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem P2M_Formalism_L2_SG_RealObj_EnergyIntQ_psiGen_const__5506ba101f82 {k r : ℕ} (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) :
    PI.BesselMapUniq.psiGen k r z (fun _ => c) = Formalism.QuantumDeterminants.psi k r z c := by sorry

alias «Formalism».«L2».«SG».«RealObj».«EnergyIntQ».«psiGen_const'» := P2M_Formalism_L2_SG_RealObj_EnergyIntQ_psiGen_const__5506ba101f82
