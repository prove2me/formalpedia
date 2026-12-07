-- Prove2me | Theorems.hex_81.hex_33.Thm_UpperTheory_GalN_V_eq_of_noRatio
-- name    : UpperTheory.GalN.V.eq_of_noRatio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:00:01.609686+00:00
-- url     : https://prove2.me/theorems/8133473e-f796-51de-9dca-8cd36003b225
-- title:
--   V: eq of no Ratio
-- statement:
--   The V construction uses the eq of no Ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/MonodromyFreeOfNoRatio.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/MonodromyFreeOfNoRatio.lean#L34-L35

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

theorem UpperTheory.GalN.V.eq_of_noRatio {x y : WD h} (k : Aw x y) {g : ↥(Weil h)} (hx : NoRatio x g) : x = y := by sorry
