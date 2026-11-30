-- Prove2me | Theorems.hex_51.hex_ef.Thm_GlobalTheory_AmpleSpreadAt_exists_preimage_basicOpen_le
-- name    : GlobalTheory.AmpleSpreadAt.exists_preimage_basicOpen_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:23:32.169253+00:00
-- url     : https://prove2.me/theorems/51efa63c-947b-514d-b578-0712ab5a5bf8
-- title:
--   Ample Spread At: exists preimage basic Open le
-- statement:
--   The Ample Spread At construction uses the exists preimage basic Open le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleSpreadFromLocalization.lean#L163-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleSpreadFromLocalization.lean#L163-L174

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Theorems.hex_84.hex_d7.Thm_GlobalTheory_AmpleSpread_exists_preimage_basicOpen_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
open GlobalTheory GlobalTheory.AmpleSpreadAt
open GlobalTheory.SecSpread GlobalTheory.LBGerm
variable {R : Type} [CommRing R] {q : PrimeSpectrum R}
  {X X' : Scheme.{0}} {p : X ⟶ Sp R} {φ : X' ⟶ X} {π : X' ⟶ Sp (Localization.AtPrime q.asIdeal)}

theorem GlobalTheory.AmpleSpreadAt.exists_preimage_basicOpen_le
    (H : IsPullback φ π p (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))) [UniversallyClosed p]
    {U : X.Opens} (hU : φ ⁻¹ᵁ U = ⊤) : ∃ f : R, f ∉ q.asIdeal ∧ p ⁻¹ᵁ PrimeSpectrum.basicOpen f ≤ U := by sorry
