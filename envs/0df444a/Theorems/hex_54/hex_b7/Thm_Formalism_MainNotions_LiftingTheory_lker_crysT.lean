-- Prove2me | Theorems.hex_54.hex_b7.Thm_Formalism_MainNotions_LiftingTheory_lker_crysT
-- name    : Formalism.MainNotions.LiftingTheory.lker_crysT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:15:54.729503+00:00
-- url     : https://prove2.me/theorems/54b7a5b3-7836-57c2-b0fb-8165400e3234
-- title:
--   Lifting Theory: lker crys T
-- statement:
--   The Lifting Theory construction uses the lker crys T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2922-L2928
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2922-L2928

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.LiftingTheory.lker_crysT (T₀ T₁ T₂ : LocLat G Qp LL O) (i : T₀.V →ₗ[LL] T₁.V) (f : T₁.V →ₗ[LL] T₂.V)
    (r : T₁.V →ₗ[LL] T₀.V) (s : T₂.V →ₗ[LL] T₁.V)
    (hri : r ∘ₗ i = LinearMap.id) (hsplit : i ∘ₗ r + s ∘ₗ f = LinearMap.id)
    (hfs : f ∘ₗ s = LinearMap.id) (hfi : f ∘ₗ i = 0)
    (hi : ∀ g x, i (T₀.ρ g x) = T₁.ρ g (i x)) (hf : ∀ g x, f (T₁.ρ g x) = T₂.ρ g (f x))
    (h1 : IsCrys PD T₁.ρ) (h2 : IsCrys PD T₂.ρ) (hFont : FontaineLe PD LL) : IsCrys PD T₀.ρ := by sorry
