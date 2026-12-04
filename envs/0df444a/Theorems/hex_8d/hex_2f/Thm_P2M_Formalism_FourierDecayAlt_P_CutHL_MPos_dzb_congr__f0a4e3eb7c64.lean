-- Prove2me | Theorems.hex_8d.hex_2f.Thm_P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_congr__f0a4e3eb7c64
-- name    : P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_congr__f0a4e3eb7c64
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:11.665647+00:00
-- url     : https://prove2.me/theorems/8d2f349d-6000-576f-a624-105d12df60f8
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb congr  f0a4e3eb7c64: P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb congr  f0a4e3eb7c64
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb congr  f0a4e3eb7c64 construction uses the P2 M Formalism Fourier Decay Alt P Cut HL MPos dzb congr  f0a4e3eb7c64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusPosOfParts.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusPosOfParts.lean#L21-L22

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL Formalism.FourierDecayAlt.P.CutHL.MPos
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.Qx5
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_congr__f0a4e3eb7c64 {f g : ℂ → E} {τ : ℂ} (h : f =ᶠ[𝓝 τ] g) : PBP.dzb f τ = PBP.dzb g τ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutHL».«MPos».«dzb_congr'» := P2M_Formalism_FourierDecayAlt_P_CutHL_MPos_dzb_congr__f0a4e3eb7c64
