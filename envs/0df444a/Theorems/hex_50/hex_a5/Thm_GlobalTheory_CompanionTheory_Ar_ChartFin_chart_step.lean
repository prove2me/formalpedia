-- Prove2me | Theorems.hex_50.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_chart_step
-- name    : GlobalTheory.CompanionTheory.Ar.ChartFin.chart_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:16.060816+00:00
-- url     : https://prove2.me/theorems/50a5cd73-8d25-5ca8-9812-0272359ec32a
-- title:
--   Chart Fin: chart step
-- statement:
--   The Chart Fin construction uses the chart step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L177-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L177-L221

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.ChartFin.chart_step {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} {x : κ → Ω}
    (M : PModel o x) {Ω' : Type} [Field Ω'] [Algebra Ω Ω'] [Algebra o Ω'] [IsScalarTower o Ω Ω'] {κ' : Type}
    {y : κ' → Ω'} (M' : PModel o y) (f : M'.X ⟶ M.X) (e : κ → κ') (hd : Dominates M'.ξ M.ξ f (algebraMap Ω Ω'))
    {c : κ} (hc : x c ≠ 0) (hne : y (e c) ≠ 0)
    (hpre : ∀ p' : Cpt M'.ξ, InChart M'.ξ y (e c) p' ↔ ∃ p : Cpt M.ξ, p.1 = f p'.1 ∧ InChart M.ξ x c p)
    (hfin : ∃ s : Finset Ω', ∀ a : Ω', a ∈ chRing o y (e c) ↔
      a ∈ Submodule.span (chRing o (fun k => algebraMap Ω Ω' (x k)) c) (s : Set Ω'))
    {U : M.X.Opens} (hUm : ∀ q : M.X, q ∈ U ↔ ∃ h : genPt M.ξ ⤳ q, InChart M.ξ x c ⟨q, h⟩) :
    IsAffineOpen (f ⁻¹ᵁ U) ∧ (f.app U).hom.Finite := by sorry
