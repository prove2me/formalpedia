-- Prove2me | Theorems.hex_8b.hex_c4.Thm_UpperTheory_GalN_Aw_dim
-- name    : UpperTheory.GalN.Aw.dim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:15:58.044468+00:00
-- url     : https://prove2.me/theorems/8bc4d145-eab6-5040-8827-108096ceeb69
-- title:
--   Aw: dim
-- statement:
--   The Aw construction uses the dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/CuspAOfAb.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/CuspAOfAb.lean#L11-L13

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspAOfAb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.WeilDeligne UpperTheory.Lit.Car
open UpperTheory UpperTheory.GalN

theorem UpperTheory.GalN.Aw.dim {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w} {x y : WD h} (k : Aw x y) :
    x.lpDim = y.lpDim := by sorry
