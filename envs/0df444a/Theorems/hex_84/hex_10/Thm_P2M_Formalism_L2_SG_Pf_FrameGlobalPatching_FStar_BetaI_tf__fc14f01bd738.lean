-- Prove2me | Theorems.hex_84.hex_10.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_tf__fc14f01bd738
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_tf__fc14f01bd738
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:43.092483+00:00
-- url     : https://prove2.me/theorems/84109f61-e864-5f24-a8c2-cc13f02495e4
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I tf  fc14f01bd738: P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I tf  fc14f01bd738
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I tf  fc14f01bd738 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Beta I tf  fc14f01bd738 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIC.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIC.lean#L40-L42

import Mathlib
import Definitions.hex_83.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIB
import Definitions.hex_e8.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIC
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut BwdBetaCut BwdNP BetaI
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_tf__fc14f01bd738 (p : PlF D) (γ : TermDef.Term D u u' F0 what₂) (b : Fin (D.R.rS + 1)) :
    (tLoc Zd p γ).f' b = (TermLoc.sgnP' D p b * frFac Zd.δ p b) •
      baseChange₂ D p (frameAct (frame (repF γ)) (admXi D γ.lam (lf D F0) (repF γ))⁻¹ b) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BetaI».«tf'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_tf__fc14f01bd738
