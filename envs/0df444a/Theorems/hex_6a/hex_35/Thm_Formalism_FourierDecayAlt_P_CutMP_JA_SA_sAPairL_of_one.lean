-- Prove2me | Theorems.hex_6a.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_sAPairL_of_one
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.sAPairL_of_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:46.914816+00:00
-- url     : https://prove2.me/theorems/6a3541cf-5103-5524-9e42-8955a286ced1
-- title:
--   SA: s APair L of one
-- statement:
--   The SA construction uses the s APair L of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairL.lean#L117-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairL.lean#L117-L150

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.sAPairL_of_one (hF : JAFFStable) (h1 : SAPairOne) : SAPairL := by sorry
