-- Prove2me | Theorems.hex_84.hex_d1.Thm_GlobalTheory_AVGood_members_good
-- name    : GlobalTheory.AVGood.members_good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:30:15.571734+00:00
-- url     : https://prove2.me/theorems/84d15161-29c6-5850-a8d6-fbd3cfa24c1a
-- title:
--   AVGood: members good
-- statement:
--   The AVGood construction uses the members good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MembersGood.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MembersGood.lean#L17-L45

import Mathlib
import Definitions.hex_a2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfMemSupport
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaAndZelevinskyPolynomialRing
import Definitions.hex_fc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalOfHypOutside
import Definitions.hex_86.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMemKOneOfSame
import Definitions.hex_40.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToralOfIsSubquotient
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceUnderFixedSplitPlace
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicEquiv
import Definitions.hex_de.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MembersGood
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.RecT GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.AVGood

theorem GlobalTheory.AVGood.members_good (hZ : GlobalTheory.Published.ZelevinskyPolynomialRing) (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness)
    (D : D7) (M : MtFam D) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E) (av : AVTied D M)
    (lv : LevelTied D M tup) (hT : TameAtG D tup) (i : D.nd.Loc) (P : D.naut.AV i) (s : SplitPlace D.host.E)
    (σ : IrrRep (GL (Fin D.R.nV) (s.w.adicCompletion D.host.E))) (hσ : IsLocS (av.S i P) s σ) :
    Good (GlobalTheory.LocLanglands.cls σ) := by sorry
