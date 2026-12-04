-- Prove2me | Theorems.hex_7b.hex_81.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LprND_gramInvE_loc
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprND.gramInvE_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:50:05.627632+00:00
-- url     : https://prove2.me/theorems/7b811663-81ed-5c6b-a444-c45ff994fa57
-- title:
--   Lpr ND: gram Inv E loc
-- statement:
--   The Lpr ND construction uses the gram Inv E loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfD.lean#L156-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfD.lean#L156-L173

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfC
import Definitions.hex_b1.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfH
import Definitions.hex_5e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGenLoc
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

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
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprND
variable {D : Formalism.BasicNotions.D7}
variable (Zd : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprND.gramInvE_loc {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → (VS D).V) (s : ι → (D.s.atP p).Ep)
    (hs : ∀ k, IsUnit (s k)) (hdet : (gramW w).det ≠ 0) :
    GramInvE (locH Zd p) (fun k => s k • baseChange₂ D p (w k)) := by sorry
