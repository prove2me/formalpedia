-- Prove2me | Theorems.hex_7c.hex_78.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolFormAll_of_top
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:56:18.521851+00:00
-- url     : https://prove2.me/theorems/7c78a5f8-847c-5694-b8b4-7f93cf4eee4d
-- title:
--   Cut BP: nf Pol Form All of top
-- statement:
--   The Cut BP construction uses the nf Pol Form All of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolAll.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolAll.lean#L7-L8

import Definitions.hex_f2.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolQuad
import Definitions.hex_ad.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolPair
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
import Definitions.hex_1b.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP

theorem Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of_top (hMeas : TopDMeasCpt) (hApx : NFApxDomAll) : NFPolFormAll := by sorry
