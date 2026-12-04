-- Prove2me | Theorems.hex_cf.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_second_shift_geometry_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.second_shift_geometry_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:20.133381+00:00
-- url     : https://prove2.me/theorems/cf07dd82-46bf-5773-a67b-e80deb26e5fc
-- title:
--   JA: second shift geometry holds
-- statement:
--   The JA construction uses the second shift geometry holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeom.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeom.lean#L11-L13

import Definitions.hex_f1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothHermitianRankTwo
import Definitions.hex_91.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceFirstVector
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_9a.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMulVecFactorization
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Definitions.hex_bd.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAssemble
import Definitions.hex_eb.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.second_shift_geometry_holds : SSn.SSnGeom := by sorry
