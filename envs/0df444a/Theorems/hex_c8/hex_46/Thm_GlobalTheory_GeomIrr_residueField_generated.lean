-- Prove2me | Theorems.hex_c8.hex_46.Thm_GlobalTheory_GeomIrr_residueField_generated
-- name    : GlobalTheory.GeomIrr.residueField_generated
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:40.285365+00:00
-- url     : https://prove2.me/theorems/c8464ea7-179b-596e-8774-c4b258927301
-- title:
--   Geom Irr: residue Field generated
-- statement:
--   The Geom Irr construction uses the residue Field generated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/MemRangeOfIsAlgebraicRatFun.lean#L138-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/MemRangeOfIsAlgebraicRatFun.lean#L138-L173

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralRatZetaOfCoeff
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompNonemptyFiniteGenFrTrdeg
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GeomIrr
open AlgebraicGeometry CategoryTheory Limits

theorem GlobalTheory.GeomIrr.residueField_generated {k K : CommRingCat.{0}} {X : Scheme.{0}} (s : X ⟶ Spec k) (i : k ⟶ K)
    (x : ↥(pullback s (Spec.map i))) (S : Subfield ((pullback s (Spec.map i)).residueField x))
    (h1 : ∀ a, ((pullback.fst s (Spec.map i)).residueFieldMap x).hom a ∈ S)
    (h2 : ∀ a, (Spec.preimage ((pullback s (Spec.map i)).fromSpecResidueField x ≫ pullback.snd _ _)).hom a ∈ S) :
    S = ⊤ := by sorry
