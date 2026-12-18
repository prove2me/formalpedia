-- Prove2me | Theorems.hex_4c.hex_e8.Thm_P2M_UpperTheory_TNZ_Isotypic__sumList_cons_c7b54c366cb3
-- name    : P2M_UpperTheory_TNZ_Isotypic__sumList_cons_c7b54c366cb3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:25:17.95533+00:00
-- url     : https://prove2.me/theorems/4ce8a7cc-01e4-54b1-a57a-9169a5f1a2ca
-- title:
--   P2 M Upper Theory TNZ Isotypic  sum List cons c7b54c366cb3: P2 M Upper Theory TNZ Isotypic  sum List cons c7b54c366cb3
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  sum List cons c7b54c366cb3 construction uses the P2 M Upper Theory TNZ Isotypic  sum List cons c7b54c366cb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L285-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L285-L285

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem P2M_UpperTheory_TNZ_Isotypic__sumList_cons_c7b54c366cb3 (x : WD h) (l : List (WD h)) : sumList (x :: l) = x.lpSum (sumList l) := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«sumList_cons» := P2M_UpperTheory_TNZ_Isotypic__sumList_cons_c7b54c366cb3
