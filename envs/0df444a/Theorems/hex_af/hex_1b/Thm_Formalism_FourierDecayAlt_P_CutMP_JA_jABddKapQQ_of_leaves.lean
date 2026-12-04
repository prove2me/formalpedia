-- Prove2me | Theorems.hex_af.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jABddKapQQ_of_leaves
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.jABddKapQQ_of_leaves
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:36:39.567122+00:00
-- url     : https://prove2.me/theorems/af1b91d9-0a40-5fd3-a2d1-13a48095c23f
-- title:
--   JA: j ABdd Kap QQ of leaves
-- statement:
--   The JA construction uses the j ABdd Kap QQ of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKapFinal.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddKapFinal.lean#L12-L13

import Definitions.hex_80.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapAsm
import Definitions.hex_79.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnDatumBd
import Definitions.hex_4e.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChainPf
import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP
import Definitions.hex_59.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.jABddKapQQ_of_leaves (hG : SSn.SSnGeom) (hP : TypeProj) : JABddKapQQ := by sorry
