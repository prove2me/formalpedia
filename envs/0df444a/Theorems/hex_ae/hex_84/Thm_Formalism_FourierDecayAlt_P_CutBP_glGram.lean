-- Prove2me | Theorems.hex_ae.hex_84.Thm_Formalism_FourierDecayAlt_P_CutBP_glGram
-- name    : Formalism.FourierDecayAlt.P.CutBP.glGram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:35:56.801395+00:00
-- url     : https://prove2.me/theorems/ae84ea69-a0e6-5bd2-9b35-941dfcaeb463
-- title:
--   Cut BP: gl Gram
-- statement:
--   The Cut BP construction uses the gl Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGram.lean#L45-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGram.lean#L45-L106

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_69.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FmSmulLeft
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_18.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.glGram : GLGram := by sorry
