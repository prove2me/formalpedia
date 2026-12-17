-- Prove2me | Theorems.hex_75.hex_41.Thm_GlobalTheory_ShFam_Pad_NModel_vdiv_symm
-- name    : GlobalTheory.ShFam.Pad.NModel.vdiv_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:27.913761+00:00
-- url     : https://prove2.me/theorems/75415f67-2721-510c-a279-e91e50d7d2a3
-- title:
--   NModel: vdiv symm
-- statement:
--   The NModel construction uses the vdiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ChiLenPicPushforwardOfIsClosedImmersion.lean#L352-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ChiLenPicPushforwardOfIsClosedImmersion.lean#L352-L353

import Mathlib
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalFirstChernSurjective
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Theorems.hex_19.hex_5b.Thm_GlobalTheory_AbLaw_H1Iso_val_res
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_CubeValues_val_res
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_KS_AdjDlog_val_res
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_3c.hex_5f.Thm_GlobalTheory_KS_VertReg_val_res
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ea.hex_ad.Thm_GlobalTheory_PowUnif_val_res
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_5e.hex_c6.Thm_GlobalTheory_TorsionZero_val_res
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ef.hex_49.Thm_GlobalTheory_WeilExp_val_res
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Pad.NModel
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : NModel O}
variable (Z)
variable {Z}

theorem GlobalTheory.ShFam.Pad.NModel.vdiv_symm (L L' : FinLB Z.X) (u : Z.GenIso L.lb L'.lb) : Z.vdiv L' L u.symm = -Z.vdiv L L' u := by sorry
