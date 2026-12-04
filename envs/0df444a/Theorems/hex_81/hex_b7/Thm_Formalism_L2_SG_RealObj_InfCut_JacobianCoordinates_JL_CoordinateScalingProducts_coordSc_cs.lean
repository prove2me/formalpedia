-- Prove2me | Theorems.hex_81.hex_b7.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_CoordinateScalingProducts_coordSc_cs
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.coordSc_cs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:08:23.92415+00:00
-- url     : https://prove2.me/theorems/81b78ade-7e44-5fa6-9e35-daa5072a1b22
-- title:
--   Coordinate Scaling Products: coord Sc cs
-- statement:
--   The Coordinate Scaling Products construction uses the coord Sc cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProdIccRange.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProdIccRange.lean#L26-L28

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_b2.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdIccRange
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts
open Formalism.L2.SG.RealObj

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.CoordinateScalingProducts.coordSc_cs {r : ℕ} (sc : ℝ) (q : (Fin r → ℂ) × ℂ) (a : Fin r) :
    coordSc r sc q a.castSucc = lam r sc a * q.1 a := by sorry
