-- Prove2me | Theorems.hex_62.hex_cf.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_dZb_comm
-- name    : Formalism.FourierDecayAlt.P.NFx4.dZ_dZb_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:48:32.892151+00:00
-- url     : https://prove2.me/theorems/62cfeb19-ae02-5113-89a1-6ce7dd2b18ad
-- title:
--   NFx4: d Z d Zb comm
-- statement:
--   The NFx4 construction uses the d Z d Zb comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L117-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L117-L135

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {U : Set ℂ}

theorem Formalism.FourierDecayAlt.P.NFx4.dZ_dZb_comm {f : ℂ → ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {w : ℂ} (hw : w ∈ U) :
    dZ (dZb f) w = dZb (dZ f) w := by sorry
