-- Prove2me | Theorems.hex_65.hex_fb.Thm_Formalism_MainNotions_PDVS_towerHyp_of_weightHyp
-- name    : Formalism.MainNotions.PDVS.towerHyp_of_weightHyp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:55.624543+00:00
-- url     : https://prove2.me/theorems/65fb7e04-6b80-5346-87a8-972f17d93d7b
-- title:
--   PDVS: tower Hyp of weight Hyp
-- statement:
--   The PDVS construction uses the tower Hyp of weight Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L152-L160

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.PDVS.towerHyp_of_weightHyp (T : ThetaX D) (h : Formalism.MainNotions.ZetaProductPairs.WtHyp T) : Hyp3 T (Formalism.MainNotions.ZetaProductPairs.parD T) := by sorry
