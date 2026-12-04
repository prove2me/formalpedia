-- Prove2me | Theorems.hex_6c.hex_2f.Thm_P2M_Formalism_L2_SG_LatBAsm__q_le_76145d23a06d
-- name    : P2M_Formalism_L2_SG_LatBAsm__q_le_76145d23a06d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:56:23.968502+00:00
-- url     : https://prove2.me/theorems/6c2fa2d8-2a41-5922-b68d-4e46909601b3
-- title:
--   P2 M Formalism L2 SG Lat BAsm  q le 76145d23a06d: P2 M Formalism L2 SG Lat BAsm  q le 76145d23a06d
-- statement:
--   The P2 M Formalism L2 SG Lat BAsm  q le 76145d23a06d construction uses the P2 M Formalism L2 SG Lat BAsm  q le 76145d23a06d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LatBAsm.lean#L174-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LatBAsm.lean#L174-L181

import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_dd.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinrankLeOfMapLe
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))

theorem P2M_Formalism_L2_SG_LatBAsm__q_le_76145d23a06d (q : Formalism.L2.SG.RealObj.FreeE w) :
    Λq w q ≤ ((Iq w q : Submodule (𝓞 D.host.E) D.host.E)).toAddSubgroup := by sorry

alias «Formalism».«L2».«SG».«LatBAsm».«Λq_le» := P2M_Formalism_L2_SG_LatBAsm__q_le_76145d23a06d
