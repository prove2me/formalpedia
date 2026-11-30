-- Prove2me | Theorems.hex_94.hex_f5.Thm_GlobalTheory_CompanionTheory_UnitFL_unit_fundamental_lemma_integral
-- name    : GlobalTheory.CompanionTheory.UnitFL.unit_fundamental_lemma_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:27.387647+00:00
-- url     : https://prove2.me/theorems/94f54b53-745a-5796-8628-2877b9b60291
-- title:
--   Unit FL: unit fundamental lemma integral
-- statement:
--   The Unit FL construction uses the unit fundamental lemma integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L426-L539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L426-L539

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem GlobalTheory.CompanionTheory.UnitFL.unit_fundamental_lemma_integral (hD : D0a) (hT : T0) (hA1 : A1) (hA2 : A2) (hA3 : A3) (hN4 : N4) (hL3 : L3)
    (hL4 : L4) (hH2 : H2) (hH3 : H3) (hH4 : H4) (hun : IsUnramifiedLoc k E) (σ : E ≃ₐ[k] E)
    (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) {n : ℕ}
    [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)]
    [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
    (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k))
    (hμE : μE.IsHaarMeasure) (hμk : μk.IsHaarMeasure)
    (hE1 : μE (unitGL (n := Fin n) E : Set (GL (Fin n) E)) = 1)
    (hk1 : μk (unitGL (n := Fin n) k : Set (GL (Fin n) k)) = 1)
    (δ : GL (Fin n) E) (γ : GL (Fin n) k) (h : GL (Fin n) E)
    (μδ : Measure (twCent (sigmaGL σ) δ)) (μγ : Measure (Subgroup.centralizer {γ}))
    (hreg : IsTwRegSemisimple σ δ) (hN : normGL σ δ = h * incl γ * h⁻¹)
    (hμδ : μδ.IsHaarMeasure) (hμγ : μγ.IsHaarMeasure)
    (hcomp : Measure.map (fun x : twCent (sigmaGL σ) δ => h⁻¹ * (x : GL (Fin n) E) * h) μδ =
      Measure.map (fun t : Subgroup.centralizer {γ} => incl (t : GL (Fin n) k)) μγ)
    (hγ : IsUnitIntegral γ) :
    twOrbIntegral (sigmaGL σ) μE δ μδ (unitFn E) = orbIntegral μk γ μγ (unitFn k) := by sorry
