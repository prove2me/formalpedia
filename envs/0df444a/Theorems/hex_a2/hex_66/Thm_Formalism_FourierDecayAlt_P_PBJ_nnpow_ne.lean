-- Prove2me | Theorems.hex_a2.hex_66.Thm_Formalism_FourierDecayAlt_P_PBJ_nnpow_ne
-- name    : Formalism.FourierDecayAlt.P.PBJ.nnpow_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:08.907537+00:00
-- url     : https://prove2.me/theorems/a26610fe-928b-5d69-9d88-f192b78ec9f6
-- title:
--   PBJ: nnpow ne
-- statement:
--   The PBJ construction uses the nnpow ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L380-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L380-L384

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ
open Formalism.FourierDecayAlt.P.PBJ.Om

theorem Formalism.FourierDecayAlt.P.PBJ.nnpow_ne (β : ℂ) (hβ : β ≠ 0) (N : ℕ) :
    (((Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ N : NNReal) : ℝ) : ℂ) ≠ 0 := by sorry
