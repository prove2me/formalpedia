-- Prove2me | Theorems.hex_a4.hex_7b.Thm_UpperTheory_GalN_aw_of_eigen
-- name    : UpperTheory.GalN.aw_of_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:07:19.384267+00:00
-- url     : https://prove2.me/theorems/a47b9583-2e69-5c99-b550-6e49371df642
-- title:
--   Gal N: aw of eigen
-- statement:
--   The Gal N construction uses the aw of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/ScalarOfCharpoly.lean#L78-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/ScalarOfCharpoly.lean#L78-L137

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilRepEquivOfCharpolyEq
import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem UpperTheory.GalN.aw_of_eigen {x y : WD h} (hp : ∀ g : Weil h, x.charPol g = y.charPol g) (h0 : y.mono0 → x = y)
    (hi : ∀ (n : ℕ) (x' y' : WDRep h (Fin n → ℂ)), WD.mk x' = x → WD.mk y' = y →
      ∀ χ : ↥(Ine (F := E) A) → ℂ, (∀ v, (∀ s, y'.ρ (ineIncl h s) v = χ s • v) → y'.N v = 0) →
        ∀ v, (∀ s, x'.ρ (ineIncl h s) v = χ s • v) → x'.N v = 0) : Aw x y := by sorry
