-- Prove2me | Theorems.hex_8e.hex_f3.Thm_GlobalTheory_GSep_Tower_self_ext
-- name    : GlobalTheory.GSep.Tower.self_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:38:53.679736+00:00
-- url     : https://prove2.me/theorems/8ef34edc-60ee-542c-ad21-bb642e0c410d
-- title:
--   Tower: self ext
-- statement:
--   The Tower construction uses the self ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasTraitsOnOfHasTraitsP.lean#L264-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasTraitsOnOfHasTraitsP.lean#L264-L267

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_c9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraitsP
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Theorems.hex_c8.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CMOrd_comm
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GSep
attribute [instance] GSet.ring GSet.field GSet.alg GSet.ar
variable {I : Type}
attribute [instance] GMem.grp GMem.comm
attribute [instance] _root_.GlobalTheory.GSep.Tower.alg

theorem GlobalTheory.GSep.Tower.self_ext {X₁ : GSet} {act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)} (h : IsAct X₁ act) {z₁ : X₁.M.Z} {V : Type} [CommRing V]
    (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) (hev : IsLocalHom ev) :
    (Tower.self X₁ act h).Ext (z₁ := z₁) (z₂ := z₁) ev (RingHom.id V) ev := by sorry
