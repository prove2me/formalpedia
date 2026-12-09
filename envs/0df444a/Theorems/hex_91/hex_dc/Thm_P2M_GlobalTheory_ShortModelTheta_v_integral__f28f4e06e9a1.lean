-- Prove2me | Theorems.hex_91.hex_dc.Thm_P2M_GlobalTheory_ShortModelTheta_v_integral__f28f4e06e9a1
-- name    : P2M_GlobalTheory_ShortModelTheta_v_integral__f28f4e06e9a1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:47:01.297549+00:00
-- url     : https://prove2.me/theorems/91dcf84a-16e8-56bf-b606-875a345e1296
-- title:
--   P2 M Global Theory Short Model Theta v integral  f28f4e06e9a1: P2 M Global Theory Short Model Theta v integral  f28f4e06e9a1
-- statement:
--   The P2 M Global Theory Short Model Theta v integral  f28f4e06e9a1 construction uses the P2 M Global Theory Short Model Theta v integral  f28f4e06e9a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaUnitFunctionShortModelIntegral.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaUnitFunctionShortModelIntegral.lean#L201-L206

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_8b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaUnitFunctionShortModelIntegral
import Theorems.hex_6f.hex_10.Thm_GlobalTheory_CurveDictionary_lgF_eq_logF
import Theorems.hex_fb.hex_fe.Thm_P2M_GlobalTheory_CurveDictionary_cc_lgF__58ac811d7bca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortModelTheta
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D
open Formalism.MainNotions.GL3Theta (G1)
open Formalism.L2.G.Pend (k0ToC wToC LTIso epOf)
open Formalism.InvariantFactorPaths.G7 (lgF)
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.L2.KerInert.BeCob (eLT vLT ThetaTie ShortIso)
open GlobalTheory.CurveDictionary (cc_lgF' lgF_eq_logF)

theorem P2M_GlobalTheory_ShortModelTheta_v_integral__f28f4e06e9a1 {l : ℕ} [Fact l.Prime] {g : G1 l} (hOk : g.Ok) (hLT : LTIso g) (n : ℕ) :
    ‖PowerSeries.coeff n (vLT hLT)‖ ≤ 1 := by sorry

alias «GlobalTheory».«ShortModelTheta».«v_integral'» := P2M_GlobalTheory_ShortModelTheta_v_integral__f28f4e06e9a1
