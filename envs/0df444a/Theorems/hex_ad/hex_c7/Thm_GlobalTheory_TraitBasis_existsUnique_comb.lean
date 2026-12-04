-- Prove2me | Theorems.hex_ad.hex_c7.Thm_GlobalTheory_TraitBasis_existsUnique_comb
-- name    : GlobalTheory.TraitBasis.existsUnique_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:57:38.550926+00:00
-- url     : https://prove2.me/theorems/adc7e94d-6a0d-5ee4-a7d8-8fbd81e1e4aa
-- title:
--   Trait Basis: exists Unique comb
-- statement:
--   The Trait Basis construction uses the exists Unique comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BasisAlongOfIndependentFibres.lean#L81-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BasisAlongOfIndependentFibres.lean#L81-L153

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueCombOfIndependentSpecialFibre
import Definitions.hex_37.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisAlongOfIndependentFibres
import Theorems.hex_7f.hex_24.Thm_GlobalTheory_SaturatedSections_existsUnique_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GenericSectionBasis
open GlobalTheory GlobalTheory.TraitBasis

theorem GlobalTheory.TraitBasis.existsUnique_comb {X B Y A G : Scheme.{0}} {L : LB G} (hL : L.IsLB) (q : X ⟶ G) (π : X ⟶ B) (N : ℤ)
    {n : ℕ} (b : Fin n → LB.Sec (LB.LinComb L (fun _ : Fin 1 => q) (fun _ => N)))
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ B) (c : Fin n → K),
      (∀ (g : Sp K ⟶ X) j, g ≫ π = x → ∑ i, c i * valF g _ ((b i).f j) = 0) → c = 0)
    {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] {χ : Sp W ⟶ B} {p : Y ⟶ Sp W} [Flat p]
    {r : Y ⟶ X} (hp : IsPullback r p π χ) {a : A ⟶ Sp (FractionRing W)} {ρ : A ⟶ Y}
    (hρ : IsPullback ρ a p (Out.jK W)) {q' : Y ⟶ G} (hq : r ≫ q = q') {φ : A ⟶ G} (hφ : ρ ≫ q' = φ)
    (hb : HasBasis (LB.LinComb L (fun _ : Fin 1 => φ) (fun _ => N)) a n)
    (s : Fin n → LB.Sec (LB.LinComb L (fun _ : Fin 1 => q') (fun _ => N)))
    (hs : ∀ i (Z : Scheme.{0}) (u : Z ⟶ Y) (z : Z) j, u z ∈ LB.wchart L (fun _ : Fin 1 => q') j →
      gs u z (LB.wchart L (fun _ : Fin 1 => q') j) ((s i).f j) =
        gs (u ≫ r) z (LB.wchart L (fun _ : Fin 1 => q) j) ((b i).f j))
    (t : LB.Sec (LB.LinComb L (fun _ : Fin 1 => q') (fun _ => N))) : ∃! c : Fin n → W, IsComb p s c t := by sorry
