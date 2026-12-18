-- Prove2me | Theorems.hex_b5.hex_72.Thm_Formalism_MainNotions_G_ChF_FamTies_chX
-- name    : Formalism.MainNotions.G.ChF.FamTies.chX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:42.883483+00:00
-- url     : https://prove2.me/theorems/b572c3d4-31d6-5b96-b3df-c2ada45d7832
-- title:
--   Fam Ties: ch X
-- statement:
--   The Fam Ties construction uses the ch X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/SiteGoodPrimeTorsion.lean#L191-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/SiteGoodPrimeTorsion.lean#L191-L195

import Definitions.hex_ff.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVinRec
import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Definitions.hex_38.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypForms
import Definitions.hex_ad.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypEvChain
import Definitions.hex_49.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLat
import Definitions.hex_c0.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypChi
import Definitions.hex_df.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_IntWOfPow
import Definitions.hex_74.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFin
import Definitions.hex_73.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ValIntN
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_e7.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocTiesOf
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Definitions.hex_6a.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_SiteGoodPrimeTorsion
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ.PValIntN Formalism.MainNotions.G.CmpJ.PInvLe
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X0 : Formalism.L2.Herm.Herm0 D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
variable {Gt : GatTies D} {c : LatCmp D} {T : ∀ u : D.what₂.Word, Forms0 D u}
variable {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Dx : DivX D} {cX : ExtraC}

theorem Formalism.MainNotions.G.ChF.FamTies.chX {E : Extra D L hT Gi Gl Kc Dx cX} {X0 : Formalism.L2.Herm.Herm0 D} {Lv} {I} (A : FamTies E X0 Lv I) :
    ∀ μ hU u w hg hq j hj, ChX ((I μ hU u w hg hq).at' j hj).st := by sorry
