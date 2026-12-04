-- Prove2me | Theorems.hex_7c.hex_69.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_germPlace_of
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.germPlace_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:13:06.672368+00:00
-- url     : https://prove2.me/theorems/7c69361f-25c7-50de-bae9-f59b6ff1051f
-- title:
--   Form Norm Sum Identities: germ Place of
-- statement:
--   The Form Norm Sum Identities construction uses the germ Place of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceAtApply.lean#L110-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceAtApply.lean#L110-L402

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_71.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableBlockIntegrand
import Definitions.hex_df.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntCut
import Definitions.hex_73.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_YGSlice
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_a2.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCongrRight
import Definitions.hex_ec.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceAtApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1000000

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.germPlace_of (hSI : SliceIntCut) (hYG : YGSlice) (hFM : FormModel) : GermPlace := by sorry
