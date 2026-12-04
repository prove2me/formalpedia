-- Prove2me | Theorems.hex_8b.hex_21.Thm_Formalism_IndefR_DiscreteSeriesPlaces_big_rec
-- name    : Formalism.IndefR.DiscreteSeriesPlaces.big_rec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:32.152737+00:00
-- url     : https://prove2.me/theorems/8b21d07c-8c00-5317-b2c5-beec5ab33e1a
-- title:
--   Discrete Series Places: big rec
-- statement:
--   The Discrete Series Places construction uses the big rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L128-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L128-L156

import Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Mathlib
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Matrix
open Formalism Formalism.IndefR Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.DiscreteSeriesPlaces.big_rec (D : D7) (n : ℕ) (hn : n = D.R.r) (ε : Fin n → Bool) :
    max (2 * (n : ℝ)) (8 * (n : ℝ) * (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ)) <
      4 * (D.R.N D.R.m : ℝ) ^ 3 + 2 * D.R.t + 6 := by sorry
