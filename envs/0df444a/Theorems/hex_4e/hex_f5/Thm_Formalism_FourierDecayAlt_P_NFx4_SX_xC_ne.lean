-- Prove2me | Theorems.hex_4e.hex_f5.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xC_ne
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.xC_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:36:23.047768+00:00
-- url     : https://prove2.me/theorems/4ef55500-5b3d-522f-b0e7-1cb2ed804171
-- title:
--   SX: x C ne
-- statement:
--   The SX construction uses the x C ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2853-L2854
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2853-L2854

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_70.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_xC_ne
import Theorems.hex_36.hex_b4.Thm_Formalism_FourierDecayAlt_P_Mx9_xC_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NFx4.SX.xC_ne (ρ : M.Ty P) (Y : ℂ) (h : Y.im ≠ 0) : M.xC P ρ Y ≠ 0 := by sorry
