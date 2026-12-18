-- Prove2me | Theorems.hex_77.hex_10.Thm_GlobalTheory_HodgeRiemFibre_hermForm_smul_one_comb
-- name    : GlobalTheory.HodgeRiemFibre.hermForm_smul_one_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:40:43.673455+00:00
-- url     : https://prove2.me/theorems/7710954d-c314-52b1-bf10-976af8d09789
-- title:
--   Hodge Riem Fibre: herm Form smul one comb
-- statement:
--   The Hodge Riem Fibre construction uses the herm Form smul one comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFramePolarizedPullback.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFramePolarizedPullback.lean#L24-L37

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_a2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapDualMapComp
import Definitions.hex_6f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnifOfOrtho
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDualFormIndep
import Definitions.hex_62.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFderivEqZero
import Definitions.hex_14.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFramePolarizedPullback
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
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
noncomputable section
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CechPic (cls lam)
open GlobalTheory GlobalTheory.HodgeRiemFibre

theorem GlobalTheory.HodgeRiemFibre.hermForm_smul_one_comb {J : Type} [DecidableEq J] {n : ℕ} (e : Fin n ≃ J) (c : ℂ) {m m' : ℕ}
    (j : Fin m → J) (j' : Fin m' → J) (a : Fin m → ℂ) (a' : Fin m' → ℂ) :
    hermForm (c • (1 : Matrix (Fin n) (Fin n) ℂ)) (∑ l, a l • (Pi.single (e.symm (j l)) (1 : ℂ) : Fin n → ℂ))
      (∑ l, a' l • (Pi.single (e.symm (j' l)) (1 : ℂ) : Fin n → ℂ)) =
      c * ∑ l : Fin m, ∑ l' : Fin m', (if j l = j' l' then a l * star (a' l') else (0 : ℂ)) := by sorry
