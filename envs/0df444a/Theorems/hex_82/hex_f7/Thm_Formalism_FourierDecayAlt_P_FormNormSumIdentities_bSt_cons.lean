-- Prove2me | Theorems.hex_82.hex_f7.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_bSt_cons
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.bSt_cons
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:05.923556+00:00
-- url     : https://prove2.me/theorems/82f7d056-b91c-5e39-baf5-a704529a8c80
-- title:
--   Form Norm Sum Identities: b St cons
-- statement:
--   The Form Norm Sum Identities construction uses the b St cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L133-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L133-L134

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

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.bSt_cons (κ : ℝ) (n : ℕ) (t : ℂ) (P : C.LPt) : D.bSt κ ((n, t) :: P) = betaZ κ n * D.bSt κ P := by sorry
