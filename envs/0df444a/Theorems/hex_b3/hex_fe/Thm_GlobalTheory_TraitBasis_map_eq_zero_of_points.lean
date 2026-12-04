-- Prove2me | Theorems.hex_b3.hex_fe.Thm_GlobalTheory_TraitBasis_map_eq_zero_of_points
-- name    : GlobalTheory.TraitBasis.map_eq_zero_of_points
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:41:27.729913+00:00
-- url     : https://prove2.me/theorems/b3fe65b3-45bb-5bae-b0d6-1c5746c11b5e
-- title:
--   Trait Basis: map eq zero of points
-- statement:
--   The Trait Basis construction uses the map eq zero of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BasisAlongOfIndependentFibres.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BasisAlongOfIndependentFibres.lean#L36-L54

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueCombOfIndependentSpecialFibre
import Definitions.hex_37.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisAlongOfIndependentFibres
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

theorem GlobalTheory.TraitBasis.map_eq_zero_of_points {X B Y : Scheme.{0}} {M : LB X} (π : X ⟶ B) {n : ℕ} (b : Fin n → LB.Sec M)
    {K : Type} [Field K]
    (H : ∀ (x : Sp K ⟶ B) (c : Fin n → K),
      (∀ (g : Sp K ⟶ X) j, g ≫ π = x → ∑ i, c i * valF g _ ((b i).f j) = 0) → c = 0)
    {R : Type} [CommRing R] {χ : Sp R ⟶ B} {p : Y ⟶ Sp R} {r : Y ⟶ X} (hp : IsPullback r p π χ)
    (κ : R →+* K) (c : Fin n → R)
    (h0 : ∀ (g : Sp K ⟶ Y) (z : Sp K) j, g ≫ p = spMap κ → (g ≫ r) z ∈ M.U j →
      ∑ i, cst (g ≫ p) z (c i) * gs (g ≫ r) z (M.U j) ((b i).f j) = 0) (i : Fin n) : κ (c i) = 0 := by sorry
