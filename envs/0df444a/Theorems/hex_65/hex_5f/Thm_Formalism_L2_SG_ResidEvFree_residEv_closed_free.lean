-- Prove2me | Theorems.hex_65.hex_5f.Thm_Formalism_L2_SG_ResidEvFree_residEv_closed_free
-- name    : Formalism.L2.SG.ResidEvFree.residEv_closed_free
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:57:51.753612+00:00
-- url     : https://prove2.me/theorems/655f94de-d7d0-570b-abd8-f34b088014b9
-- title:
--   Resid Ev Free: resid Ev closed free
-- statement:
--   The Resid Ev Free construction uses the resid Ev closed free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ResidEvFree.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ResidEvFree.lean#L97-L98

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

theorem Formalism.L2.SG.ResidEvFree.residEv_closed_free (𝒞 : FamClass) : Closed 𝒞 fun Fm _ => S.ResidEv Fm := by sorry
