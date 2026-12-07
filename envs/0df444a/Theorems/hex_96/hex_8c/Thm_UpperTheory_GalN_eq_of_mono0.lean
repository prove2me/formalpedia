-- Prove2me | Theorems.hex_96.hex_8c.Thm_UpperTheory_GalN_eq_of_mono0
-- name    : UpperTheory.GalN.eq_of_mono0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:21:08.301594+00:00
-- url     : https://prove2.me/theorems/968cf0a3-81f6-5b8a-bca4-02fd338ee916
-- title:
--   Gal N: eq of mono0
-- statement:
--   The Gal N construction uses the eq of mono0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/MonodromyFreeOfEigenvalueRatio.lean#L292-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/MonodromyFreeOfEigenvalueRatio.lean#L292-L297

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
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
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

theorem UpperTheory.GalN.eq_of_mono0 {x y : WD h} (hc : ∀ g, x.charPol g = y.charPol g) (hx : x.mono0) (hy : y.mono0) : x = y := by sorry
