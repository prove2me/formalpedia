-- Prove2me | Theorems.hex_68.hex_3c.Thm_GlobalTheory_OriginCohom_finrank_homology
-- name    : GlobalTheory.OriginCohom.finrank_homology
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:35.417747+00:00
-- url     : https://prove2.me/theorems/683cf773-5421-54cf-8dd8-6e59270af723
-- title:
--   Origin Cohom: finrank homology
-- statement:
--   The Origin Cohom construction uses the finrank homology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankMumfordBundleCechHomologyOrigin.lean#L40-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankMumfordBundleCechHomologyOrigin.lean#L40-L108

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AcyclicityLemmaDepthDifferentialCokernelsFiniteL
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_7d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechFiniteVanishesOffOrigin
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBallQuotientEqSumMulFdeg
import Definitions.hex_ab.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CokerDualMapEquivResidueFieldOfOrigin
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularLocalRingAndRingKrullDimEqOfPolAV
import Definitions.hex_2f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankMumfordBundleCechHomologyOrigin
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.OriginCohom

theorem GlobalTheory.OriginCohom.finrank_homology (K : Type) [Field K] [IsAlgClosed K] (R : Type) [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] (χ₀ : R →ₐ[K] K) (O : Type) [CommRing O] [Algebra R O]
    [(RingHom.ker χ₀).IsPrime] [IsLocalization.AtPrime O (RingHom.ker χ₀)] [IsRegularLocalRing O]
    (g : ℕ) (hg : ringKrullDim O = g) (C : CochainComplex (ModuleCat.{0} R) ℕ)
    (hz : ∀ p, g < p → IsZero (C.X p)) (hflat : ∀ p, Module.Flat R (C.X p))
    (hfin : ∀ p, Module.Finite R (C.homology p))
    (hsupp : ∀ χ : R →ₐ[K] K, χ ≠ χ₀ → ∀ p, ∃ r : R, χ r ≠ 0 ∧ ∀ z : C.homology p, r • z = 0)
    (C' : CochainComplex (ModuleCat.{0} O) ℕ)
    (e : ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R O)).mapHomologicalComplex _).obj C ≅ C')
    (hq : ∀ (E : CochainComplex (ModuleCat.{0} O) ℕ) (φ : E ⟶ C'),
      (∀ p, Module.Free O (E.X p) ∧ Module.Finite O (E.X p)) →
      (∀ (R' : Type) [CommRing R'] [Algebra O R'], QuasiIso
        (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap O R')).mapHomologicalComplex _).map φ)) →
      Nonempty ((Module.Dual O (E.X 0) ⧸ LinearMap.range (E.d 0 1).hom.dualMap) ≃ₗ[O]
        IsLocalRing.ResidueField O)) (n : ℕ) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K R)).obj (C.homology n)) ∧
      Module.finrank K ((ModuleCat.restrictScalars (algebraMap K R)).obj (C.homology n)) =
        if n = g then 1 else 0 := by sorry
