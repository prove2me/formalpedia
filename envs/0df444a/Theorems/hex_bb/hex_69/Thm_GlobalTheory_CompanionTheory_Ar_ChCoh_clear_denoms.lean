-- Prove2me | Theorems.hex_bb.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_ChCoh_clear_denoms
-- name    : GlobalTheory.CompanionTheory.Ar.ChCoh.clear_denoms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:39:58.731719+00:00
-- url     : https://prove2.me/theorems/bb69d62c-5899-5640-9f45-3eed689554bb
-- title:
--   Ch Coh: clear denoms
-- statement:
--   The Ch Coh construction uses the clear denoms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenOnChart.lean#L71-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenOnChart.lean#L71-L96

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartUnitBasicOpenStatement
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeExistsUniquePointStatement
import Definitions.hex_10.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtChartLocalizationStatement
import Definitions.hex_f5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenOnChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChCoh
variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] (ι : A →+* Ω) {E : Type} [AddCommGroup E] [Module Ω E]
  [Module A E]

theorem GlobalTheory.CompanionTheory.Ar.ChCoh.clear_denoms (hsm : ∀ (a : A) (e : E), a • e = ι a • e) {S : Subring Ω}
    (hfrac : ∀ a ∈ S, ∃ u v : A, IsU S (ι v) ∧ a = ι u / ι v) (s : Set E) {e : E}
    (he : e ∈ Submodule.span S s) : ∃ v : A, IsU S (ι v) ∧ v • e ∈ Submodule.span A s := by sorry
