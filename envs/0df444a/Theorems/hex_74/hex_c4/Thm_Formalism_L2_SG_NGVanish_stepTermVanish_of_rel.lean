-- Prove2me | Theorems.hex_74.hex_c4.Thm_Formalism_L2_SG_NGVanish_stepTermVanish_of_rel
-- name    : Formalism.L2.SG.NGVanish.stepTermVanish_of_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:05:06.914968+00:00
-- url     : https://prove2.me/theorems/74c48d01-0962-5a30-b97a-fdd2b41865df
-- title:
--   NGVanish: step Term Vanish of rel
-- statement:
--   The NGVanish construction uses the step Term Vanish of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGVanish.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGVanish.lean#L89-L90

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGVanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGVanish.stepTermVanish_of_rel (h : FormRelC) : StepTermVanish := by sorry
