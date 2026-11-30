-- Prove2me | Theorems.hex_4f.hex_ce.Thm_Formalism_MainNotions_LiftingTheory_lqb_rat
-- name    : Formalism.MainNotions.LiftingTheory.lqb_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:19:28.58906+00:00
-- url     : https://prove2.me/theorems/4fce6e2c-3af5-5dca-9f0b-5b601a4a2c1b
-- title:
--   Lifting Theory: lqb rat
-- statement:
--   The Lifting Theory construction uses the lqb rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4226-L4252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4226-L4252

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
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA

theorem Formalism.MainNotions.LiftingTheory.lqb_rat (W : LocWach PD LL O v n) {T₀ T₁ T₂ : LocLat G Qp LL O}
    (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L) (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ) (M : ℕ) (hE : lqb_DDLeft W ι π)
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π M)
    (y₁ z₁ : W.DD T₁) (hy₁ : W.Q ^ M • y₁ ∈ W.N T₁) (hz₁ : ∃ m ∈ W.N T₁, z₁ = W.X • m)
    (hdef : ∃ d, W.map ι d = (W.γ T₁ y₁ - y₁) - (W.φD T₁ z₁ - z₁)) :
    ∃ k : ℕ, ∃ y₀ z₀ : W.DD T₀, W.Q ^ M • y₀ ∈ W.N T₀ ∧ (∃ m ∈ W.N T₀, z₀ = W.X • m) ∧
      W.map ι ((W.γ T₀ y₀ - y₀) - (W.φD T₀ z₀ - z₀)) =
        (PD.p ^ k : ℕ) • ((W.γ T₁ y₁ - y₁) - (W.φD T₁ z₁ - z₁)) := by sorry
