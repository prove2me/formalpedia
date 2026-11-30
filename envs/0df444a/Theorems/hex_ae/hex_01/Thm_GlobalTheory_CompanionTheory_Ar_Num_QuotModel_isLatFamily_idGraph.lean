-- Prove2me | Theorems.hex_ae.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isLatFamily_idGraph
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isLatFamily_idGraph
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:46:37.332622+00:00
-- url     : https://prove2.me/theorems/ae01eb05-944b-55e0-a459-91d4bbd347d6
-- title:
--   Quot Model: is Lat Family id Graph
-- statement:
--   The Quot Model construction uses the is Lat Family id Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L45-L56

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

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isLatFamily_idGraph {x : (Σ k, ι k) → Ω} {A B' : (∀ k, ι k) → AddSubgroup V}
    (hA : IsLatFamily o x A) (hB : IsLatFamily o x B') : IsLatFamily o x (idGraph A B') := by sorry
