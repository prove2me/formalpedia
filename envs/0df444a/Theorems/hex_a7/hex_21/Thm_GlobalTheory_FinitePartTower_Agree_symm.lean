-- Prove2me | Theorems.hex_a7.hex_21.Thm_GlobalTheory_FinitePartTower_Agree_symm
-- name    : GlobalTheory.FinitePartTower.Agree.symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:28:53.521625+00:00
-- url     : https://prove2.me/theorems/a721a374-95d6-5e66-89d9-829f343cbb7d
-- title:
--   Agree: symm
-- statement:
--   The Agree construction uses the symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianExtensionAbelianGenericHenselian.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianExtensionAbelianGenericHenselian.lean#L34-L35

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
import Definitions.hex_27.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianExtensionAbelianGenericHenselian
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_Mean4O_TieArOn_thick
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt GlobalTheory.AdicColimit IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out (thick thickObj thickMap jK)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FinitePartTower
variable {R : Type} [CommRing R] {I : Ideal R} {G Gt : Over (Sp R)} {H : ∀ e : ℕ, Over (Sp (R ⧸ I ^ (e + 1)))}
  (F : ∀ e, (H e).left ⟶ G.left) (Ft : ∀ e, (H e).left ⟶ Gt.left)
variable {F Ft}

theorem GlobalTheory.FinitePartTower.Agree.symm {T : Over (Sp R)} {x : T ⟶ G} {y : T ⟶ Gt} (h : Agree F Ft x y) : Agree Ft F y x := by sorry
