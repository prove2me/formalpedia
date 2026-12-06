-- Prove2me | Theorems.hex_5d.hex_e1.Thm_GlobalTheory_TorsionModel_exists_integral_points
-- name    : GlobalTheory.TorsionModel.exists_integral_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:42:30.362533+00:00
-- url     : https://prove2.me/theorems/5de1c58a-c8d9-53d4-8185-032aa05ce092
-- title:
--   Torsion Model: exists integral points
-- statement:
--   The Torsion Model construction uses the exists integral points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmEllipticCurveGaloisTorsionSections.lean#L60-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmEllipticCurveGaloisTorsionSections.lean#L60-L104

import Mathlib
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtDvrOfCardTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_6e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmEllipticCurveGaloisTorsionSections
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureLift
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionModel

theorem GlobalTheory.TorsionModel.exists_integral_points (hM : Out.MulNSt) {R : Type} [CommRing R] [Module.Finite ℤ R] (P : Out.PolAV (Sp R))
    (σ : R →+* ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : IntermediateField ℚ ℂ) (_ : NumberField N) (_ : IsGalois ℚ N) (f : R →+* 𝓞 N),
      ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)).comp f = σ ∧ ∀ x : Over.mk (spMap σ) ⟶ P.A, x ^ n = 1 →
        ∃ y : Over.mk (spMap f) ⟶ P.A, y ^ n = 1 ∧
          spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)) ≫ y.left = x.left := by sorry
