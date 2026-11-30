-- Prove2me | Theorems.hex_8a.hex_3e.Thm_GlobalTheory_BKLatticeCochain_lift_iff
-- name    : GlobalTheory.BKLatticeCochain.lift_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:26:22.754158+00:00
-- url     : https://prove2.me/theorems/8a3e69f1-9a1e-57cf-a9b0-a3987ff88b34
-- title:
--   BKLattice Cochain: lift iff
-- statement:
--   The BKLattice Cochain construction uses the lift iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftBlochKatoCocycleIffOrthogonalLattice.lean#L160-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftBlochKatoCocycleIffOrthogonalLattice.lean#L160-L272

import Mathlib
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BKLatticeCochain
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions TensorProduct Matrix
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] {r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) [Algebra Qp LL]
variable {H : Type} [Group H] [TopologicalSpace H] (e : H ≃* G) (he : Continuous e) (he' : Continuous e.symm)
include he he'

theorem GlobalTheory.BKLatticeCochain.lift_iff [TopologicalSpace Qp] [TopologicalSpace LL] [IsTopologicalRing LL] [IsDomain O]
    [IsDiscreteValuationRing O] (hG : GoodO (Qp := Qp) LL O) (hBK : bkBCore PD)
    (ρ ρ' : Representation LL G (Fin r → LL)) (M M' : H → Matrix (Fin r) (Fin r) O) (χ : H → O)
    (hρ : ∀ g x, ρ (e g) x = ((M g).map (algebraMap O LL)).mulVec x)
    (hρ' : ∀ g x, ρ' (e g) x = ((M' g).map (algebraMap O LL)).mulVec x)
    (cρ : ∀ x, Continuous fun g => ρ g x) (cρ' : ∀ x, Continuous fun g => ρ' g x)
    (hχ : ∀ g, algebraMap O LL (χ g) = ((cycLL PD LL (e g) : LLˣ) : LL))
    (hM : ∀ g, (M g).transpose * M' g = χ g • (1 : Matrix (Fin r) (Fin r) O)) (hdR : IsDR PD ρ)
    (ϖ : O) (hϖ : Irreducible ϖ) (y : H → Fin r → O)
    (hy : ∀ a, IsLocallyConstant fun g => IsLocalRing.residue O (y g a))
    (hyc : ∀ g h a, y (g * h) a - (y g a + (M' g).mulVec (y h) a) ∈ IsLocalRing.maximalIdeal O) :
    (∃ y' : H → Fin r → O, (fun g a => algebraMap O LL (y' (e.symm g) a)) ∈ finiteCocycles PD ρ' ∧
        ∀ g a, y' g a - y g a ∈ IsLocalRing.maximalIdeal O) ↔
      ∀ d : H → Fin r → O, (fun g a => algebraMap O LL (d (e.symm g) a)) ∈ finiteCocycles PD ρ →
        ∃ f : H → KmodO O, IsLocallyConstant f ∧ ∀ g h,
          (Submodule.Quotient.mk ((algebraMap O (FractionRing O) ϖ)⁻¹ *
            algebraMap O (FractionRing O) (d g ⬝ᵥ (M' g).mulVec (y h))) : KmodO O) =
            χ g • f h - f (g * h) + f g := by sorry
