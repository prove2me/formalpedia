-- Prove2me | Theorems.hex_a9.hex_e2.Thm_P2M_UpperTheory_TNZ_Isotypic__res___apply_747e8453a5c9
-- name    : P2M_UpperTheory_TNZ_Isotypic__res___apply_747e8453a5c9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:25:26.157343+00:00
-- url     : https://prove2.me/theorems/a9e2c84b-8dfb-5fa4-bb15-0d7dde8f9d71
-- title:
--   P2 M Upper Theory TNZ Isotypic  res   apply 747e8453a5c9: P2 M Upper Theory TNZ Isotypic  res   apply 747e8453a5c9
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  res   apply 747e8453a5c9 construction uses the P2 M Upper Theory TNZ Isotypic  res   apply 747e8453a5c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L276-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L276-L277

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res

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

theorem P2M_UpperTheory_TNZ_Isotypic__res___apply_747e8453a5c9 (a : WDRep h V) (U : Submodule ℂ V) (hU : ∀ σ, ∀ v ∈ U, a.ρ σ v ∈ U) (σ : Weil h)
    (x : U) : ((res a U hU).ρ σ x : V) = a.ρ σ x := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«res_ρ_apply» := P2M_UpperTheory_TNZ_Isotypic__res___apply_747e8453a5c9
