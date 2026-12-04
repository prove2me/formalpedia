-- Prove2me | Theorems.hex_77.hex_90.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_fvec_cs__90b64a3665ed
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_fvec_cs__90b64a3665ed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:52:01.148326+00:00
-- url     : https://prove2.me/theorems/77903029-99b0-505c-bd04-3e9793da65a1
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut fvec cs  90b64a3665ed: P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut fvec cs  90b64a3665ed
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut fvec cs  90b64a3665ed construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut fvec cs  90b64a3665ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaK.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaK.lean#L78-L82

import Mathlib
import Definitions.hex_8b.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaT
import Definitions.hex_ae.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfJ
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open BwdCut BwdBetaCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
variable {u u' F0 what₂}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaCut
variable {T T' : D.host.E}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_fvec_cs__90b64a3665ed (F : LFlag (VS D) D.R.rS T) (i : Fin D.R.rS) : frame F i.castSucc = F.fl.e i := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BwdBetaCut».«fvec_cs'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_fvec_cs__90b64a3665ed
