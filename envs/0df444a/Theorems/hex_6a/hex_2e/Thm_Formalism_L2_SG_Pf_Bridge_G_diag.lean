-- Prove2me | Theorems.hex_6a.hex_2e.Thm_Formalism_L2_SG_Pf_Bridge_G_diag
-- name    : Formalism.L2.SG.Pf.Bridge.G_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:54:29.317639+00:00
-- url     : https://prove2.me/theorems/6a2eb815-dc9a-58f6-a7c1-c285038e5ca4
-- title:
--   Bridge: G diag
-- statement:
--   The Bridge construction uses the G diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L110-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L110-L135

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {K : Type} [Field K] (σ : K →+* ℂ) (κ : ℂ) (r : ℕ)

theorem Formalism.L2.SG.Pf.Bridge.G_diag (Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (a b : Fin (r + 1) → ℂ) (TT : ℝ)
    (hl : ‖a (Fin.last r)‖ * ‖b (Fin.last r)‖ = 1) :
    ‖RealObj.Dl (Matrix.diagonal a * Y * Matrix.diagonal b) (r + 1)‖ ^ 2 -
        TT * ‖RealObj.Dl (Matrix.diagonal a * Y * Matrix.diagonal b) r‖ ^ 2 =
      (‖∏ i : Fin r, a (Fin.castLE (Nat.le_succ r) i)‖ * ‖∏ i : Fin r, b (Fin.castLE (Nat.le_succ r) i)‖) ^ 2 *
        (‖RealObj.Dl Y (r + 1)‖ ^ 2 - TT * ‖RealObj.Dl Y r‖ ^ 2) := by sorry
