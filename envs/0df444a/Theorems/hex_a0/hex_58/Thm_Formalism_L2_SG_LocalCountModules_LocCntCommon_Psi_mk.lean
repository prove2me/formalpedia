-- Prove2me | Theorems.hex_a0.hex_58.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_Psi_mk
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.Psi_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:50.359936+00:00
-- url     : https://prove2.me/theorems/a058231a-baea-5bd4-9117-282ab64bd574
-- title:
--   Loc Cnt Common: Psi mk
-- statement:
--   The Loc Cnt Common construction uses the Psi mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/HSumRight.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/HSumRight.lean#L86-L87

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.Psi_mk {r : ℕ} {t : Term V M r} (hg : GoodL H t) (u : ↥(MMsharp H t)) :
    Psi H hg (ddMk H t u) = Submodule.Quotient.mk (sharpEquiv H t (unit_gramH H hg) u) := by sorry
