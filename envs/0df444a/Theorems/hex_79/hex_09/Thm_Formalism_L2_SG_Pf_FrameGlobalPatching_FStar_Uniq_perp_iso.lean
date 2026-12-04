-- Prove2me | Theorems.hex_79.hex_09.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_perp_iso
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.perp_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:18:22.496488+00:00
-- url     : https://prove2.me/theorems/790926b8-83f1-518f-8b53-4fb86f7c0daa
-- title:
--   Uniq: perp iso
-- statement:
--   The Uniq construction uses the perp iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L267-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L267-L269

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.AtPt Matrix Polynomial
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.perp_iso {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hiso : ∀ x y, (VS D).hT (n x) (n y) = (VS D).hT x y)
    (hfix : ∀ x ∈ F0.X, n x = x) (w : (VS D).V) (hw : ∀ x ∈ F0.X, (VS D).hT x w = 0) :
    ∀ x ∈ F0.X, (VS D).hT x (n w) = 0 := by sorry
