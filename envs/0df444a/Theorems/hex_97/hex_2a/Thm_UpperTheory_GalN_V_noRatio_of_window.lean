-- Prove2me | Theorems.hex_97.hex_2a.Thm_UpperTheory_GalN_V_noRatio_of_window
-- name    : UpperTheory.GalN.V.noRatio_of_window
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:43.461165+00:00
-- url     : https://prove2.me/theorems/972ac27f-1c04-590a-bf7c-ae726cb304d7
-- title:
--   V: no Ratio of window
-- statement:
--   The V construction uses the no Ratio of window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/MonodromyFreeOfNoRatio.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/MonodromyFreeOfNoRatio.lean#L37-L44

import Definitions.hex_5a.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SphericalOfHasSat
import Definitions.hex_b4.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_MonodromyFreeOfNoRatio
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
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem UpperTheory.GalN.V.noRatio_of_window {x : WD h} {g : ↥(Weil h)} (hg : deg g = 1) {c : ℝ}
    (hx : ∀ α ∈ x.eig g, c < ‖α‖ ∧ ‖α‖ < ((normV w : ℕ) : ℝ) * c) : NoRatio x g := by sorry
