-- Prove2me | Theorems.hex_59.hex_86.Thm_P2M_UpperTheory_TNZ_Isotypic__exists_elt_c891aefcd7f1
-- name    : P2M_UpperTheory_TNZ_Isotypic__exists_elt_c891aefcd7f1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:28:12.091722+00:00
-- url     : https://prove2.me/theorems/5986b509-e14b-5bed-9d73-d179599a8734
-- title:
--   P2 M Upper Theory TNZ Isotypic  exists elt c891aefcd7f1: P2 M Upper Theory TNZ Isotypic  exists elt c891aefcd7f1
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  exists elt c891aefcd7f1 construction uses the P2 M Upper Theory TNZ Isotypic  exists elt c891aefcd7f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L229-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L229-L232

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_LocM_Per_Rel_elt
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_TwoStepUnipotent_exists_elt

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

theorem P2M_UpperTheory_TNZ_Isotypic__exists_elt_c891aefcd7f1 (a : WDRep h V) {m : ℕ} (ψ : Fin m → Weil h →* ℂˣ) (g : Gam a ψ) :
    ∃ t, g = elt a ψ t := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«exists_elt» := P2M_UpperTheory_TNZ_Isotypic__exists_elt_c891aefcd7f1
