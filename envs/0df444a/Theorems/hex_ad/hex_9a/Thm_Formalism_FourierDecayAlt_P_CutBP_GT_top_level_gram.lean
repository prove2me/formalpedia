-- Prove2me | Theorems.hex_ad.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_gram
-- name    : Formalism.FourierDecayAlt.P.CutBP.GT.top_level_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:38:36.70074+00:00
-- url     : https://prove2.me/theorems/ad9a8d21-4f89-5e77-b090-4739a81b518b
-- title:
--   GT: top level gram
-- statement:
--   The GT construction uses the top level gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopA.lean#L69-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopA.lean#L69-L146

import Definitions.hex_74.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTop
import Definitions.hex_65.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVNonloc
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_fe.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.GT.top_level_gram : TopGram1 := by sorry
