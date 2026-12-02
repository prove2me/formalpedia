-- Prove2me | Theorems.hex_64.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_exists_transversal
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.exists_transversal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:28:20.856053+00:00
-- url     : https://prove2.me/theorems/64a664af-e1a5-5f01-8568-f02fd356bc45
-- title:
--   Cusp: exists transversal
-- statement:
--   The Cusp construction uses the exists transversal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsFundamentalSet.lean#L28-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsFundamentalSet.lean#L28-L65

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_b7.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMahlerCompactness
import Definitions.hex_14.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFundamentalSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.Cusp.exists_transversal {α ι : Type*} [MeasurableSpace α] [Countable ι] (X : Set α)
    (hX : MeasurableSet X) (A : ι → α → α) (hA : ∀ i, Measurable (A i)) (ψ : α → ℝ)
    (hψ : Measurable ψ) (hinj : Set.InjOn ψ X) (Rel : α → α → Prop)
    (hmaps : ∀ i, Set.MapsTo (A i) X X)
    (hrel : ∀ t ∈ X, ∀ t' ∈ X, Rel t t' ↔ ∃ i, t' = A i t)
    (hrefl : ∀ t ∈ X, Rel t t) (hsymm : ∀ t t', Rel t t' → Rel t' t)
    (htrans : ∀ t t' t'', Rel t t' → Rel t' t'' → Rel t t'')
    (hfin : ∀ t ∈ X, ∀ c : ℝ, {i | ψ (A i t) ≤ c}.Finite) :
    ∃ FF : Set α, MeasurableSet FF ∧ FF ⊆ X ∧ (∀ t ∈ X, ∃ t' ∈ FF, Rel t t') ∧
      ∀ t ∈ FF, ∀ t' ∈ FF, Rel t t' → t = t' := by sorry
