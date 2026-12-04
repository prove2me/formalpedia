-- Prove2me | Theorems.hex_85.hex_10.Thm_P2M_GlobalTheory_CompRat_FixedConst__SpecIso_fromSpecResidueField_4602f5a7b4af
-- name    : P2M_GlobalTheory_CompRat_FixedConst__SpecIso_fromSpecResidueField_4602f5a7b4af
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:55:31.4975+00:00
-- url     : https://prove2.me/theorems/8510b7ca-40c0-55ae-ab6a-a9709c35eec3
-- title:
--   P2 M Global Theory Comp Rat Fixed Const  Spec Iso from Spec Residue Field 4602f5a7b4af: P2 M Global Theory Comp Rat Fixed Const  Spec Iso from Spec Residue Field 4602f5a7b4af
-- statement:
--   The P2 M Global Theory Comp Rat Fixed Const  Spec Iso from Spec Residue Field 4602f5a7b4af construction uses the P2 M Global Theory Comp Rat Fixed Const  Spec Iso from Spec Residue Field 4602f5a7b4af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CoefficientFieldAlgClosedInFunctionFieldsOfPerio.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CoefficientFieldAlgClosedInFunctionFieldsOfPerio.lean#L133-L137

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountableFractionRingMvPolynomial
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_0d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RegularFunctionConstOfFiniteValuesOnPeriodSpaceStatement
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefficientFieldAlgClosedInFunctionFieldsOfPerio
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.FixedConst
open Polynomial

theorem P2M_GlobalTheory_CompRat_FixedConst__SpecIso_fromSpecResidueField_4602f5a7b4af {Y : Scheme.{0}} (ξ : Y) :
    (Y.fromSpecResidueField ξ).appTop ≫ (Scheme.ΓSpecIso _).hom = Y.evaluation ⊤ ξ trivial := by sorry

alias «GlobalTheory».«CompRat».«FixedConst».«ΓSpecIso_fromSpecResidueField» := P2M_GlobalTheory_CompRat_FixedConst__SpecIso_fromSpecResidueField_4602f5a7b4af
