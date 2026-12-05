-- Prove2me | Theorems.hex_ce.hex_54.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_self_of_projection
-- name    : Formalism.L2.FormalSeriesBounds.rank_maximal_self_of_projection
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:44.945421+00:00
-- url     : https://prove2.me/theorems/ce5470fa-e2f7-508e-a1ef-4dfd4f8294ba
-- title:
--   Formal Series Bounds: rank maximal self of projection
-- statement:
--   The Formal Series Bounds construction uses the rank maximal self of projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfOfProjection.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfOfProjection.lean#L12-L14

import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Definitions.hex_9a.hex_dc.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfOfProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.rank_maximal_self_of_projection (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) :
    RankMaximalSelfOfNondegenerate := by sorry
