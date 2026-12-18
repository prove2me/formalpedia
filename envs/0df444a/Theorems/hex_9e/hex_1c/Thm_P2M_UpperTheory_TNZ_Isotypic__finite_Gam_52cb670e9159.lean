-- Prove2me | Theorems.hex_9e.hex_1c.Thm_P2M_UpperTheory_TNZ_Isotypic__finite_Gam_52cb670e9159
-- name    : P2M_UpperTheory_TNZ_Isotypic__finite_Gam_52cb670e9159
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:37:19.812551+00:00
-- url     : https://prove2.me/theorems/9e1cf58d-c199-5d30-85a9-2f406540b7ea
-- title:
--   P2 M Upper Theory TNZ Isotypic  finite Gam 52cb670e9159: P2 M Upper Theory TNZ Isotypic  finite Gam 52cb670e9159
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  finite Gam 52cb670e9159 construction uses the P2 M Upper Theory TNZ Isotypic  finite Gam 52cb670e9159 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L204-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L204-L211

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_42.hex_7f.Thm_GlobalTheory_ZH_MinorModel_finite_Gam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem P2M_UpperTheory_TNZ_Isotypic__finite_Gam_52cb670e9159 (a : WDRep h V) {m : ℕ} (ψ : Fin m → Weil h →* ℂˣ) (hψ : ∀ b, IsSmooth (ψ b)) :
    Finite (Gam a ψ) := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«finite_Gam» := P2M_UpperTheory_TNZ_Isotypic__finite_Gam_52cb670e9159
