-- Prove2me | Theorems.hex_5b.hex_b9.Thm_P2M_RH_Formalism_L2_SG_Pf_Carrier_CarPinTor_trHyp_C_6569a172abe88104
-- name    : P2M_RH_Formalism_L2_SG_Pf_Carrier_CarPinTor_trHyp_C_6569a172abe88104
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:09:56.673488+00:00
-- url     : https://prove2.me/theorems/5bb9e83c-2483-536d-a1ca-a1f112f5deae
-- title:
--   P2 M RH Formalism L2 SG Pf Carrier Car Pin Tor tr Hyp C 6569a172abe88104: P2 M RH Formalism L2 SG Pf Carrier Car Pin Tor tr Hyp C 6569a172abe88104
-- statement:
--   The P2 M RH Formalism L2 SG Pf Carrier Car Pin Tor tr Hyp C 6569a172abe88104 construction uses the P2 M RH Formalism L2 SG Pf Carrier Car Pin Tor tr Hyp C 6569a172abe88104 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HaarTrHolds.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HaarTrHolds.lean#L14-L18

import Mathlib
import Definitions.hex_bc.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EPerpMid
import Definitions.hex_3e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HaarTrHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinTor
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.LocWSOf Formalism.MainNotions.S
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {θ : ℝ} (C : Choice X θ)

theorem P2M_RH_Formalism_L2_SG_Pf_Carrier_CarPinTor_trHyp_C_6569a172abe88104 (u : D.what₂.Word) (τ : D.what₂.Tau) :
    Formalism.L2.SG.Pf.Bridge.TrHyp (PtRepPf.frU X u (vOf X τ)) (C.Q τ) (C.Qi τ)
      (fun a : Fin D.R.rS => frS D ^ (D.R.rS - (a : ℕ))) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Carrier».«CarPinTor».«trHyp_C» := P2M_RH_Formalism_L2_SG_Pf_Carrier_CarPinTor_trHyp_C_6569a172abe88104
