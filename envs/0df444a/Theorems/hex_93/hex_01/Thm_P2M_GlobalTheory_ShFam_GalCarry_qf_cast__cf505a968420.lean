-- Prove2me | Theorems.hex_93.hex_01.Thm_P2M_GlobalTheory_ShFam_GalCarry_qf_cast__cf505a968420
-- name    : P2M_GlobalTheory_ShFam_GalCarry_qf_cast__cf505a968420
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:25.574041+00:00
-- url     : https://prove2.me/theorems/930112dc-adf8-5085-a264-b07254e731f6
-- title:
--   P2 M Global Theory Sh Fam Gal Carry qf cast  cf505a968420: P2 M Global Theory Sh Fam Gal Carry qf cast  cf505a968420
-- statement:
--   The P2 M Global Theory Sh Fam Gal Carry qf cast  cf505a968420 construction uses the P2 M Global Theory Sh Fam Gal Carry qf cast  cf505a968420 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedMetricAtAllRadii.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedMetricAtAllRadii.lean#L17-L19

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedMetricAtAllRadii
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open Matrix GlobalTheory.GradedNorm

theorem P2M_GlobalTheory_ShFam_GalCarry_qf_cast__cf505a968420 {m m' : ℕ} (h : m = m') (M : Matrix (Fin m') (Fin m') ℂ) (v : Fin m → ℂ) :
    star v ⬝ᵥ M.submatrix (Fin.cast h) (Fin.cast h) *ᵥ v = star (v ∘ Fin.cast h.symm) ⬝ᵥ M *ᵥ (v ∘ Fin.cast h.symm) := by sorry

alias «GlobalTheory».«ShFam».«GalCarry».«qf_cast'» := P2M_GlobalTheory_ShFam_GalCarry_qf_cast__cf505a968420
