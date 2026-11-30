-- Prove2me | Theorems.hex_a8.hex_76.Thm_GlobalTheory_AmpleSpreadAt_exists_sec_preimage_nonzeroLocus_eq
-- name    : GlobalTheory.AmpleSpreadAt.exists_sec_preimage_nonzeroLocus_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:23:35.028592+00:00
-- url     : https://prove2.me/theorems/a8768f65-eb81-53b1-aa87-97fa2c555dac
-- title:
--   Ample Spread At: exists sec preimage nonzero Locus eq
-- statement:
--   The Ample Spread At construction uses the exists sec preimage nonzero Locus eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleSpreadFromLocalization.lean#L54-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleSpreadFromLocalization.lean#L54-L106

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Theorems.hex_bf.hex_55.Thm_GlobalTheory_AmpleSpread_exists_sec_preimage_nonzeroLocus_eq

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

theorem GlobalTheory.AmpleSpreadAt.exists_sec_preimage_nonzeroLocus_eq
    (H : IsPullback φ π p (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))) [CompactSpace X]
    [X.IsSeparated] {L : LB X} (hL : L.IsLB) (s : (L.pull φ).Sec) :
    ∃ θ : L.Sec, φ ⁻¹ᵁ Out.nonzeroLocus θ = Out.nonzeroLocus s := by sorry
