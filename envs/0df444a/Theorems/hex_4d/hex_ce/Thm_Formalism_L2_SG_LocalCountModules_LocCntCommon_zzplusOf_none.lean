-- Prove2me | Theorems.hex_4d.hex_ce.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_zzplusOf_none
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.zzplusOf_none
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:53:01.070918+00:00
-- url     : https://prove2.me/theorems/4dcebbf9-4e46-592c-9139-4ab88cebaa9d
-- title:
--   Loc Cnt Common: zzplus Of none
-- statement:
--   The Loc Cnt Common construction uses the zzplus Of none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/Common.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/Common.lean#L60-L63

import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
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
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.zzplusOf_none (hs : M.split = none) {r : ℕ} (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (T T' : F) : HermSp.ZZplusOf M Zh T T' = Zh := by sorry
