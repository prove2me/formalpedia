-- Prove2me | Theorems.hex_c2.hex_36.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_count
-- name    : Formalism.MainNotions.N.Ln34.UniversalFiltration.count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:37:00.795927+00:00
-- url     : https://prove2.me/theorems/c236f77a-7bbb-5f1f-abd6-eee41a1f1c9c
-- title:
--   Universal Filtration: count
-- statement:
--   The Universal Filtration construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalFiltrationHolds.lean#L40-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalFiltrationHolds.lean#L40-L109

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem Formalism.MainNotions.N.Ln34.UniversalFiltration.count (τ : K →ₐ[Qp] LL) [FiniteDimensional LL ↥(DdRE PD ρ τ)] {r : ℕ}
    (Phi : (Fin r → LL) →ₗ[LL] V ⊗[Qp] BdR) (hinj : Function.Injective Phi)
    (Oth : Submodule LL (V ⊗[Qp] BdR)) (hIO : Disjoint (LinearMap.range Phi) Oth)
    (hcomap : ∀ a : ℤ, finrank LL ↥((FildR PD ρ τ a ⊔ Oth).comap Phi) = finrank LL ↥(FildR PD ρ τ a))
    (hdR' : finrank LL ↥(DdRE PD ρ τ) = r) (FC : ℤ → Submodule LL (V ⊗[Qp] BdR))
    (hFC : ∀ a, FC a = FildR PD ρ τ a ⊔ Oth)
    (S η m : ℕ) (upτ : Bool) (bτ : ℕ)
    (hj : JumpsInV PD ρ τ (deep upτ bτ S ∪ Set.Icc (-(η : ℤ)) η)) (hηb : η < bτ)
    (hm : ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD ρ τ a ≤ m) :
    (upτ = true →
      (∀ i : ℤ, i < -((bτ : ℤ) + S) → ∀ d : Fin r → LL, Phi d ∈ FC (-i) → d = 0) ∧
      r ≤ finrank LL ↥((FC bτ).comap Phi) + m) ∧
    (upτ = false → finrank LL ↥((FC (-(bτ : ℤ) + 1)).comap Phi) ≤ m) := by sorry
