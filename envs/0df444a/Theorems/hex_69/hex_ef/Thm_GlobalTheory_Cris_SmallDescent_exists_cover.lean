-- Prove2me | Theorems.hex_69.hex_ef.Thm_GlobalTheory_Cris_SmallDescent_exists_cover
-- name    : GlobalTheory.Cris.SmallDescent.exists_cover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:24:45.289259+00:00
-- url     : https://prove2.me/theorems/69effc43-6d4a-5020-8308-defe4bdc9f23
-- title:
--   Small Descent: exists cover
-- statement:
--   The Small Descent construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L91-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L91-L123

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}

theorem GlobalTheory.Cris.SmallDescent.exists_cover {K : Type} {U : K → X.Opens} (hU : ⨆ i, U i = ⊤) (T : Thick κ s) :
    ∃ (σ : Finset T.B), Ideal.span (σ : Set T.B) = ⊤ ∧
      ∀ x ∈ σ, ∀ (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ x) → IsSmall κ s U S := by sorry
