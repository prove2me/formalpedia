-- Prove2me | Theorems.hex_b0.hex_ff.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_divAB
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_divAB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:39.969744+00:00
-- url     : https://prove2.me/theorems/b0ff2038-bb7b-5954-beef-75bd9612106a
-- title:
--   Pf: sx div AB
-- statement:
--   The Pf construction uses the sx div AB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveFirstVariable.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveFirstVariable.lean#L30-L49

import Definitions.hex_36.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpParamOfEquivZero
import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_divAB {be : MvPowerSeries (Fin 2) (K0 p)} (h : BeProp p be) : DivAB (inParam p be) := by sorry
