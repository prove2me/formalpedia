-- Prove2me | Theorems.hex_80.hex_4a.Thm_UpperTheory_GalN_V_monodromyFree_of_noRatio
-- name    : UpperTheory.GalN.V.monodromyFree_of_noRatio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:58:51.004859+00:00
-- url     : https://prove2.me/theorems/804a83fc-7577-595a-94e8-323367131d55
-- title:
--   V: monodromy Free of no Ratio
-- statement:
--   The V construction uses the monodromy Free of no Ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/MonodromyFreeOfNoRatio.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/MonodromyFreeOfNoRatio.lean#L15-L32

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

theorem UpperTheory.GalN.V.monodromyFree_of_noRatio {y : WD h} {g : ↥(Weil h)} (hy : NoRatio y g) : y.mono0 := by sorry
