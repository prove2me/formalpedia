-- Prove2me | Theorems.hex_9f.hex_d4.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_isLocPt_toStd
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocPt_toStd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:34.835483+00:00
-- url     : https://prove2.me/theorems/9fd47ed4-ab01-5bf0-b2a3-35e914057cd0
-- title:
--   Form Norm Sum Identities: is Loc Pt to Std
-- statement:
--   The Form Norm Sum Identities construction uses the is Loc Pt to Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L23-L25

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.isLocPt_toStd (r : ℕ) (g : ℝ) (hg : 0 < g) (P : C.LPt) (i : ℕ) (hP : D.IsLocPt P i) :
    D.IsLocPt (D.toStd r g 1 P) i := by sorry
