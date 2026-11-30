-- Prove2me | Theorems.hex_70.hex_e8.Thm_Formalism_MainNotions_J_periodBound_at_level_of_twisted
-- name    : Formalism.MainNotions.J.periodBound_at_level_of_twisted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:27.827844+00:00
-- url     : https://prove2.me/theorems/70e8cf40-9b01-5cc4-bde8-c31ed751c3a1
-- title:
--   J: period Bound at level of twisted
-- statement:
--   The J construction uses the period Bound at level of twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLl.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLl.lean#L23-L26

import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.periodBound_at_level_of_twisted {Dx : DivX D} {T : TwForms D} (hD : DGamDef D) (hE : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.ETDef D u L)
    (hN : NuAtTDef D L) (hG : LevelPrimeCoprimeStabiliser D) (hp : PeriodClassSumWeyl D) (h6T : TwistedChainIntegral D T) (hpT : TwistedPeriodIntegral D Dx T)
    (hTw : LevelPrimeColumnOtherTuples D Dx T) (h5 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u) (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) : PeriodBoundAtLevelPrime D L := by sorry
