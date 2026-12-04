-- Prove2me | Theorems.hex_cf.hex_dd.Thm_Formalism_IndefR_DiscreteSeriesPlaces_lamAt_of_b
-- name    : Formalism.IndefR.DiscreteSeriesPlaces.lamAt_of_b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:37.452151+00:00
-- url     : https://prove2.me/theorems/cfdd6687-5122-5479-9585-4923f84c8ce7
-- title:
--   Discrete Series Places: lam At of b
-- statement:
--   The Discrete Series Places construction uses the lam At of b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesParameterPos.lean#L18-L21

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

theorem Formalism.IndefR.DiscreteSeriesPlaces.lamAt_of_b {R : Ranks} (hc : HCParam R) (c : ℕ) (h1 : R.k - 1 ≤ c) (h2 : c - (R.k - 1) < R.m) :
    lamAt hc c = -hc.b ⟨c - (R.k - 1), h2⟩ := by sorry
