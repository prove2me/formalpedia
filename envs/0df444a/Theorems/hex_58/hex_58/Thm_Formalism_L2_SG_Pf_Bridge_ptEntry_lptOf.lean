-- Prove2me | Theorems.hex_58.hex_58.Thm_Formalism_L2_SG_Pf_Bridge_ptEntry_lptOf
-- name    : Formalism.L2.SG.Pf.Bridge.ptEntry_lptOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:33:52.356805+00:00
-- url     : https://prove2.me/theorems/5858fa99-dec2-5d64-a53b-ec45bb53a91b
-- title:
--   Bridge: pt Entry lpt Of
-- statement:
--   The Bridge construction uses the pt Entry lpt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L37-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean#L37-L59

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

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

theorem Formalism.L2.SG.Pf.Bridge.ptEntry_lptOf (hκ : star κ = -κ) : ∀ (L : List (K × ℕ)) (o i j : ℕ),
    o + (L.map Prod.snd).sum ≤ r + 1 → i < (L.map Prod.snd).sum → j < (L.map Prod.snd).sum →
    Formalism.FourierDecayAlt.D.ptEntry (lptOf σ κ r o L) i j = Af κ r (o + i) * σ (Formalism.MainNotions.S.ptEntry L i j) * Bf κ r (o + j)
  := by sorry
