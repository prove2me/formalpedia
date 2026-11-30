-- Prove2me | Theorems.hex_98.hex_64.Thm_PI_LocCntLat_GC_ddMk_smul
-- name    : PI.LocCntLat.GC.ddMk_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:44:57.578605+00:00
-- url     : https://prove2.me/theorems/9864d26f-b973-5c73-9cf1-ce713bd30092
-- title:
--   GC: dd Mk smul
-- statement:
--   The GC construction uses the dd Mk smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvPf.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvPf.lean#L19-L20

import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
import Definitions.hex_58.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem PI.LocCntLat.GC.ddMk_smul (H : HermSp M V) {r : ℕ} (t : Term V M r) (c : M.L.O) (a : ↥(MMsharp H t)) :
    ddMk H t (c • a) = c • ddMk H t a := by sorry
