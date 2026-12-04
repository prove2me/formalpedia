-- Prove2me | Theorems.hex_a2.hex_55.Thm_Formalism_L2_SG_ResidEvFree_cycSplit_holds
-- name    : Formalism.L2.SG.ResidEvFree.cycSplit_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:53:30.483708+00:00
-- url     : https://prove2.me/theorems/a255522a-cb2a-5bf6-afbd-2127d0ec88f6
-- title:
--   Resid Ev Free: cyc Split holds
-- statement:
--   The Resid Ev Free construction uses the cyc Split holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ResidEvFree.lean#L74-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ResidEvFree.lean#L74-L74

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ResidEvFree
open Formalism.MainNotions.ShortIntervalPrimes Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open NumberField Ideal

theorem Formalism.L2.SG.ResidEvFree.cycSplit_holds : CycSplit := by sorry
