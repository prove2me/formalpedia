-- Prove2me | Theorems.hex_7c.hex_4d.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohGoodPf_vP_eq__0b02d59746e1
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohGoodPf_vP_eq__0b02d59746e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:38:51.843489+00:00
-- url     : https://prove2.me/theorems/7c4dd827-33c5-5cb1-9f8e-87648add1391
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Good Pf v P eq  0b02d59746e1: P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Good Pf v P eq  0b02d59746e1
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Good Pf v P eq  0b02d59746e1 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Coh Good Pf v P eq  0b02d59746e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfG.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarCohPfG.lean#L91-L95

import Mathlib
import Definitions.hex_95.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfF
import Definitions.hex_23.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfG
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open CohCut
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.CohGoodPf
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
variable (Zd : LocDat D) (p : PlF D)
variable {Zd p}
variable {u' : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohGoodPf_vP_eq__0b02d59746e1 (γ : TermDef.Term D u u' F0 what₂) (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (hs : (Zd.M p).split = none) : vP Zd p γ F'₂ = fun k => sK Zd p k • baseChange₂ D p (wG F0 F'₂ k) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«CohGoodPf».«vP_eq'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_CohGoodPf_vP_eq__0b02d59746e1
