-- Prove2me | Theorems.hex_77.hex_52.Thm_P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__self_67b89334d0f3
-- name    : P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__self_67b89334d0f3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:48.963478+00:00
-- url     : https://prove2.me/theorems/7752d480-066d-513d-8f8c-ae2dd8daf955
-- title:
--   P2 M Formalism L2 SG NGCut Normal Integrality y T  self 67b89334d0f3: P2 M Formalism L2 SG NGCut Normal Integrality y T  self 67b89334d0f3
-- statement:
--   The P2 M Formalism L2 SG NGCut Normal Integrality y T  self 67b89334d0f3 construction uses the P2 M Formalism L2 SG NGCut Normal Integrality y T  self 67b89334d0f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FramesMem.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FramesMem.lean#L59-L67

import Mathlib
import Definitions.hex_62.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AbsNormTG
import Definitions.hex_79.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorEqPointMinor
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_6c.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FramesMem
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) {u u' : D.what₂.Word}

theorem P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__self_67b89334d0f3 (t : TauC Y u u') :
    brS (VS D) (NormalVectorPairings.yT' Y u u' t) (NormalVectorPairings.yT' Y u u' t) =
      brS (VS D) (NormalVectorPairings.yv t.frame.fl (X.Fu u)) (NormalVectorPairings.yv t.frame.fl (X.Fu u)) := by sorry

alias «Formalism».«L2».«SG».«NGCut».«NormalIntegrality».«yT'_self» := P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__self_67b89334d0f3
