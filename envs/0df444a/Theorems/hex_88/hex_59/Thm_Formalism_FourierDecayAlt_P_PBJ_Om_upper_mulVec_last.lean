-- Prove2me | Theorems.hex_88.hex_59.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_upper_mulVec_last
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.upper_mulVec_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:09.399135+00:00
-- url     : https://prove2.me/theorems/88599c5f-3061-5182-8797-fcb2f399afe8
-- title:
--   Om: upper mul Vec last
-- statement:
--   The Om construction uses the upper mul Vec last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L162-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L162-L171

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om

theorem Formalism.FourierDecayAlt.P.PBJ.Om.upper_mulVec_last {m : ℕ} (u : G.UT (m + 1) → ℂ) (x : Fin (m + 1) → ℂ) :
    (G.upper u *ᵥ x) (Fin.last m) = x (Fin.last m) := by sorry
