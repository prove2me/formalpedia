-- Prove2me | Theorems.hex_a1.hex_98.Thm_Formalism_FourierDecayAlt_P_pb_exhPic_of_mkTop
-- name    : Formalism.FourierDecayAlt.P.pb_exhPic_of_mkTop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:19:03.670317+00:00
-- url     : https://prove2.me/theorems/a198c745-bca9-56b3-bd63-b9e82b52ba83
-- title:
--   P: pb exh Pic of mk Top
-- statement:
--   The P construction uses the pb exh Pic of mk Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbHeadTopOfMkTop.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbHeadTopOfMkTop.lean#L20-L24

import Definitions.hex_56.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
import Definitions.hex_c2.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXHeadFam
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_1a.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbEquiv2
import Definitions.hex_00.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbRight2
import Definitions.hex_69.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSmooth
import Definitions.hex_53.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSupp2
import Definitions.hex_d0.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXRadSliceTop
import Definitions.hex_b9.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXSliceTop
import Definitions.hex_16.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXTopPt
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_73.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopUnipotentIntegralPositive
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Definitions.hex_29.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameParameterRegularity
import Definitions.hex_df.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOf
import Definitions.hex_2d.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOfMkTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.pb_exhPic_of_mkTop (hMk : CutEX.MkTop) : PBI.ExhPic := by sorry
