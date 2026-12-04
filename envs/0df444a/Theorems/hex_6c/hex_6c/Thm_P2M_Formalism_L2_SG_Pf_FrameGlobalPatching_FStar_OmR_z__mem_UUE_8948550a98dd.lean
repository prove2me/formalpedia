-- Prove2me | Theorems.hex_6c.hex_6c.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_z__mem_UUE_8948550a98dd
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_z__mem_UUE_8948550a98dd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:23.404483+00:00
-- url     : https://prove2.me/theorems/6c6ca2f9-e46f-53c4-b2f0-1070e910801b
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Om R z  mem UUE 8948550a98dd: P2 M Formalism L2 SG Pf Frame Global Patching FStar Om R z  mem UUE 8948550a98dd
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Om R z  mem UUE 8948550a98dd construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Om R z  mem UUE 8948550a98dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarOmRepPf.lean#L191-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarOmRepPf.lean#L191-L195

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_z__mem_UUE_8948550a98dd (F : LFlag S r T) (F' : LFlag S r T') (hF' : IsLift Λ F') : F'.fl.z ∈ UUE Λ F F' := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«OmR».«z'_mem_UUE» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_z__mem_UUE_8948550a98dd
