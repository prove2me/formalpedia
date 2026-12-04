-- Prove2me | Theorems.hex_bc.hex_66.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_RI_muS_right
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.RI.muS_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:48:46.237933+00:00
-- url     : https://prove2.me/theorems/bc66c62c-f991-5ca3-86ce-af2623c0969c
-- title:
--   RI: mu S right
-- statement:
--   The RI construction uses the mu S right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SigmaFiniteOfB.lean#L82-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SigmaFiniteOfB.lean#L82-L118

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_da.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkMulVecEs
import Definitions.hex_50.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ExistsPowMulPredGe
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_29.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SigmaFiniteOfB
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
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.RI
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {k r : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.RI.muS_right {z : Fin (2 * r + k + 1) → ℂ} (hz : Formalism.QuantumDeterminants.inWb k r z) (hT : 0 < Formalism.QuantumDeterminants.Tz k r z)
    {μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)} (hW : Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW)
    (hN : Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN) :
    ∀ s ∈ Formalism.QuantumDeterminants.Sset k r z, (Formalism.MainNotions.S.muS μW μN).map (Formalism.FourierDecayAlt.B.rmulF s) = Formalism.MainNotions.S.muS μW μN := by sorry
