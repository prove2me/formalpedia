-- Prove2me | Theorems.hex_cb.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_quotEquiv_symm
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotEquiv_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:53.817264+00:00
-- url     : https://prove2.me/theorems/cb110ead-620f-484a-929e-9b19db5c77be
-- title:
--   Quot Model: quot Equiv symm
-- statement:
--   The Quot Model construction uses the quot Equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L94-L107

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotEquiv_symm {x : (Σ k, ι k) → Ω} {A A' : (∀ k, ι k) → AddSubgroup V}
    {B B' : (∀ k, ι k) → AddSubgroup V₁} (h : QuotEquiv o x A A' B B') :
    QuotEquiv o x B B' A A' := by sorry
