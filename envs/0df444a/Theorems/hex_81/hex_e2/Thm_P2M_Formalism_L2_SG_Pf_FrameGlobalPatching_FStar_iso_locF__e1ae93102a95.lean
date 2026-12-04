-- Prove2me | Theorems.hex_81.hex_e2.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_iso_locF__e1ae93102a95
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_iso_locF__e1ae93102a95
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:49:33.361473+00:00
-- url     : https://prove2.me/theorems/81e211e3-e4b6-5b6c-8ba6-23ec151faced
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar iso loc F  e1ae93102a95: P2 M Formalism L2 SG Pf Frame Global Patching FStar iso loc F  e1ae93102a95
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar iso loc F  e1ae93102a95 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar iso loc F  e1ae93102a95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfD.lean#L207-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfD.lean#L207-L231

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfC
import Definitions.hex_b1.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfH
import Definitions.hex_5e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGenLoc
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc.HermSp.LprU
open LprND
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_iso_locF__e1ae93102a95 (p : PlF D) {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') :
    Iso' (locH Zd p) (locF' Zd p F') := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«iso_locF'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_iso_locF__e1ae93102a95
