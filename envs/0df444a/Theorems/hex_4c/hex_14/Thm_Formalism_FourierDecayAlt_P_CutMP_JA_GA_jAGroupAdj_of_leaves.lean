-- Prove2me | Theorems.hex_4c.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_jAGroupAdj_of_leaves
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.GA.jAGroupAdj_of_leaves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:52:01.961371+00:00
-- url     : https://prove2.me/theorems/4c146bca-5011-526d-aa54-ddea02919968
-- title:
--   GA: j AGroup Adj of leaves
-- statement:
--   The GA construction uses the j AGroup Adj of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGroupAdjCut.lean#L123-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGroupAdjCut.lean#L123-L255

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.GA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.JA.GA.jAGroupAdj_of_leaves (hCut : GACutGraded) (hComm : GAJComm) (hPair : GAPair) : JAGroupAdj := by sorry
