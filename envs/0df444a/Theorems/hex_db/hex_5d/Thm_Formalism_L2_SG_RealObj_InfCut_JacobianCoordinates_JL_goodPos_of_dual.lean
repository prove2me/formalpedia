-- Prove2me | Theorems.hex_db.hex_5d.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_goodPos_of_dual
-- name    : Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.goodPos_of_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:42.372468+00:00
-- url     : https://prove2.me/theorems/db5dc145-f0de-5524-be4c-4c32355f9021
-- title:
--   JL: good Pos of dual
-- statement:
--   The JL construction uses the good Pos of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ExistsPowMulPredGe.lean#L46-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ExistsPowMulPredGe.lean#L46-L72

import Mathlib
import Definitions.hex_60.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacLocOfHpk
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_50.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ExistsPowMulPredGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.goodPos_of_dual {r : ℕ} (e f : Fin r → Fin n → ℂ) (z z'' : Fin n → ℂ) (hee : ∀ a b, hJ ε (e a) (e b) = 0)
    (hez : ∀ a, hJ ε (e a) z = 0) (hez'' : ∀ a, hJ ε (e a) z'' = 0)
    (hef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0) (hfz : ∀ b, hJ ε z (f b) = 0)
    (hfz'' : ∀ b, hJ ε z'' (f b) = 0) : GoodPos ε e z z'' := by sorry
