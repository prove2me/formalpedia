-- Prove2me | Theorems.hex_ca.hex_a8.Thm_GlobalTheory_ArcCM_CxFibre_chi_eq
-- name    : GlobalTheory.ArcCM.CxFibre.chi_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:07:03.348793+00:00
-- url     : https://prove2.me/theorems/caa82515-510d-5b3e-be3e-7b0425199ed4
-- title:
--   Cx Fibre: chi eq
-- statement:
--   The Cx Fibre construction uses the chi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsComplexArcDatumCmFibre.lean#L64-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsComplexArcDatumCmFibre.lean#L64-L132

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Definitions.hex_ab.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsInverseUnitTower
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RosatiAdjIffLamEq
import Definitions.hex_82.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingActIffOAct
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_5e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionOfDiagonalCMAction
import Definitions.hex_0c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPELObjectOfPrimitivePeriodMapUniformised
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSymmetricIffExistsGen
import Definitions.hex_23.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsComplexArcDatumCmFibre
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.CxFibre

theorem GlobalTheory.ArcCM.CxFibre.chi_eq {G : Over (Sp ℂ)} [GrpObj G] {L : LB G.left} (hL : L.IsLB) (f : G ⟶ G)
    (w : LB.Gen (LB.LinComb L (K := Fin 4)
        ![(padd G (𝟙 _) f).left, 𝟙 G.left, f.left, (toUnit G ≫ η[G]).left] ![1, -2, -1, 2])) (hw : w.IsGen)
    {g : ℕ} (u : HolUnif G L g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ) (h : u.IsAH Hm χ)
    (W : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hW : ∀ z, u.ex (W z) = u.ex z ≫ f) (l m : u.Λ) (hm : (m : Fin g → ℂ) = W l) :
    χ l = Complex.exp (Real.pi * Complex.I * ((hermForm Hm l m).im : ℂ)) := by sorry
