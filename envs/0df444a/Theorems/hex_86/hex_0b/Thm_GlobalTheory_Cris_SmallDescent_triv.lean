-- Prove2me | Theorems.hex_86.hex_0b.Thm_GlobalTheory_Cris_SmallDescent_triv
-- name    : GlobalTheory.Cris.SmallDescent.triv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:38:44.902141+00:00
-- url     : https://prove2.me/theorems/860bcc4b-c292-5342-a0bc-2dbaabeef328
-- title:
--   Small Descent: triv
-- statement:
--   The Small Descent construction uses the triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L270-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L270-L310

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
variable {K : Type} {U : K → X.Opens}

theorem GlobalTheory.Cris.SmallDescent.triv (hU : ⨆ i, U i = ⊤)
    (f : ∀ {S S' : Thick κ s} (_ : S ⟶ S'), IsSmall κ s U S → S'.B)
    (hf : ∀ {S S' S'' : Thick κ s} (u : S ⟶ S') (v : S' ⟶ S'') h h',
      f (u ≫ v) h = v.φ (f u h) + f v h') (T : Thick κ s) :
    ∃ e : ∀ (S : Thick κ s) (_ : T ⟶ S), IsSmall κ s U S → S.B,
      ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h',
        f u h = e S' (a ≫ u) h' - u.φ (e S a h) := by sorry
