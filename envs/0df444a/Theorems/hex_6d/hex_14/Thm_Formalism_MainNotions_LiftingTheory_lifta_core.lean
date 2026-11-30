-- Prove2me | Theorems.hex_6d.hex_14.Thm_Formalism_MainNotions_LiftingTheory_lifta_core
-- name    : Formalism.MainNotions.LiftingTheory.lifta_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:54.045619+00:00
-- url     : https://prove2.me/theorems/6d149eb9-2dcf-5427-aca6-bb41517ded7e
-- title:
--   Lifting Theory: lifta core
-- statement:
--   The Lifting Theory construction uses the lifta core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1050-L1139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1050-L1139

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
open Polynomial Formalism.CoboundaryTransfers

theorem Formalism.MainNotions.LiftingTheory.lifta_core (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (A : Type) [CommRing A] [Algebra ℤ_[ℓ] A]
    (B : Base ℤ_[ℓ] A) (M : ℕ) (u : ℤ_[ℓ]ˣ) (jumps : Finset ℤ) (c : ℤ → ℤ_[ℓ])
    (hp : B.p = ℓ) (hPhi : B.PhiX (ℓ - 1)) (hγX : B.GammaX ((u : ℤ_[ℓ]) ^ (ℓ - 1)))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = 1)
    (hc : ∀ j : ℤ, (ℓ : ℤ_[ℓ]) * c j = 1 - ((u ^ (-j) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
    (D₀ D₁ D₂ : Type)
    [AddCommGroup D₀] [Module A D₀] [Module ℤ_[ℓ] D₀] [IsScalarTower ℤ_[ℓ] A D₀]
    [AddCommGroup D₁] [Module A D₁] [Module ℤ_[ℓ] D₁] [IsScalarTower ℤ_[ℓ] A D₁]
    [AddCommGroup D₂] [Module A D₂] [Module ℤ_[ℓ] D₂] [IsScalarTower ℤ_[ℓ] A D₂]
    (W₀ : WachMod B M D₀) (W₁ : WachMod B M D₁) (W₂ : WachMod B M D₂) (S : SES W₀ W₁ W₂)
    (δ : D₀ →ₗ[ℤ_[ℓ]] D₀) (I : Ideal A) [IsAdicComplete I W₀.N]
    (hδ : ∀ y, B.X • δ y = W₀.γ y - y) (hQI : B.Q ∈ I) (hφI : ∀ a ∈ I, B.φ a ∈ I)
    (hZ : ∀ y, W₀.QInv y → (ℓ : ℤ_[ℓ]) • y ∈ W₀.N → y ∈ W₀.N)
    (hSemi : Formalism.RepresentationBoundsCohomology.N2.SemiA W₀ δ c jumps) (eW : ℕ) (hCK : CokerKilled S eW) (hRS : RatSurj S) :
    Lifts S ((ℓ : ℤ_[ℓ]) ^ (eW + Formalism.RepresentationBoundsCohomology.N2.eUA ℓ M (Formalism.RepresentationBoundsCohomology.N2.JSet jumps M))) := by sorry
