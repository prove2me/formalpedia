-- Prove2me | Theorems.hex_cc.hex_82.Thm_GlobalTheory_TauForm_dvd_ord_sub
-- name    : GlobalTheory.TauForm.dvd_ord_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:38:58.438369+00:00
-- url     : https://prove2.me/theorems/cc82af78-200d-5e11-84f7-dfe93e3b664a
-- title:
--   Tau Form: dvd ord sub
-- statement:
--   The Tau Form construction uses the dvd ord sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharactersRestrictLinearToTraitUniformisation.lean#L103-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharactersRestrictLinearToTraitUniformisation.lean#L103-L187

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Definitions.hex_d4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedUniformization
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_74.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnits
import Definitions.hex_ad.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalBundlePairingCompatiblePullback
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_9a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreePerpLabelKernelWeights
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_8f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionMapUniformisationGenericStatement
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjEqAddKummerTorusTorsionPointStatement
import Definitions.hex_f1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaMovesTameRootStatement
import Definitions.hex_14.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameInertiaFixedDvdValuationOrderStatement
import Definitions.hex_7c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitTauCoordinateAddNsmulFirstVariableStatement
import Definitions.hex_89.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTraitNonlocalTorusExtensionStatement
import Definitions.hex_d4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtendSplitTorusHomOverDvrStatement
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationTorusMonoAndFactorStatement
import Definitions.hex_90.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaFixesAbelianPartOfTorsionPointStatement
import Definitions.hex_45.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusCharacterRestrictionCommutesRingActionStatement
import Definitions.hex_c8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusCharacterRestrictionTraitSurjectiveStatement
import Definitions.hex_49.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionUniformisationEqRestrictCharactersStatement
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharactersRestrictLinearToTraitUniformisation
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TauForm
open GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues

theorem GlobalTheory.TauForm.dvd_ord_sub {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {R : Type} [CommRing R] [IsDomain R]
    [IsLocalRing R] [CharZero R] {t : SAB H (Sp R)} (P : PELUnif (maximalIdeal R) t) (hR : AdmBase R (maximalIdeal R))
    {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W] {t' : SAB H (Sp W)}
    (P' : PELUnif (maximalIdeal W) t') (hW : AdmBase W (maximalIdeal W)) {g : R →+* W} (m : SABMap t' t (spMap g))
    (ρ : P.D.toPre.X →+ P'.D.toPre.X) (gK : FractionRing R →+* FractionRing W)
    (hgK : ∀ r, gK (algebraMap R _ r) = algebraMap W _ (g r))
    {F : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing W) F]
    (hF : ∀ x, algebraMap (FractionRing R) F x = algebraMap (FractionRing W) F (gK x))
    {k : ℕ} (hk : IsUnit (k : R)) {ϖ : W} (hϖ : Irreducible ϖ) (O : ValuationSubring F) (φ : W →+* O)
    (σ : F →ₐ[FractionRing W] F) (π : F) (hφ : IsLocalHom φ)
    (eφ : ∀ w, (φ w : F) = algebraMap (FractionRing W) F (algebraMap W (FractionRing W) w))
    (hσ : ∀ x ∈ O, O.valuation (σ x - x) < 1)
    (hπ : π ^ k = algebraMap (FractionRing W) F (algebraMap W (FractionRing W) ϖ)) (hζ : IsPrimitiveRoot (σ π / π) k)
    (hT : ∀ (τ : Multiplicative P.D.toPre.X →* Fˣ) (τ' : Multiplicative P'.D.toPre.X →* Fˣ)
      (q : QkPt P.D.toPre F k) (q' : QkPt P'.D.toPre F k) (v : Sp F ⟶ t.G.left) (v' : Sp F ⟶ t'.G.left),
      τ' ^ k = 1 → (∀ χ, τ (Multiplicative.ofAdd χ) = τ' (Multiplicative.ofAdd (ρ χ))) →
      q.y = 0 → GlobalTheory.UT.IsTor τ q.g → q'.y = 0 → GlobalTheory.UT.IsTor τ' q'.g →
      GlobalTheory.FlatTors.IsImage P F k q v → GlobalTheory.FlatTors.IsImage P' F k q' v' → v = v' ≫ m.φ)
    {a b : P.D.toPre.X} {x : (FractionRing R)ˣ} {x' : (FractionRing W)ˣ} (hx : IsTauCoord P.D.toPre a b x)
    (hx' : IsTauCoord P'.D.toPre (ρ a) (ρ b) x') :
    (k : ℤ) ∣ (ord_vw W).toFun (Units.map gK.toMonoidHom x) - (ord_vw W).toFun x' := by sorry
