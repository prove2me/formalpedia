-- Prove2me | Theorems.hex_58.hex_51.Thm_PositivityTheory_UnitaryDecomposition_exists_intertwiner
-- name    : PositivityTheory.UnitaryDecomposition.exists_intertwiner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:39:45.556377+00:00
-- url     : https://prove2.me/theorems/5851b413-f03c-5632-83ee-d051582768b3
-- title:
--   Unitary Decomposition: exists intertwiner
-- statement:
--   The Unitary Decomposition construction uses the exists intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ExistsIntertwiner.lean#L23-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ExistsIntertwiner.lean#L23-L102

import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_7b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_Lev0_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
variable {G K K' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [SFinite ν] [ν.IsMulLeftInvariant]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

theorem PositivityTheory.UnitaryDecomposition.exists_intertwiner {ρ : G → K →L[ℂ] K} {σ : G → K' →L[ℂ] K'} (hρ : URep ρ) (hσ : URep σ)
    (hirr : ∀ S : Submodule ℂ K', IsClosed (S : Set K') → (∀ g, ∀ v ∈ S, σ g v ∈ S) → S = ⊥ ∨ S = ⊤) (κ : ℝ)
    (hS : ∀ v w v' w' : K', ∫ g, ⟪w, σ g v⟫_ℂ * conj ⟪w', σ g v'⟫_ℂ ∂ν = κ * (⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ))
    (w : K') (hw : w ≠ 0) (hm : Integrable (fun h => ⟪w, σ h w⟫_ℂ) ν) (a : K) :
    ∃ j : K' →L[ℂ] K, (∀ g x, j (σ g x) = ρ g (j x)) ∧ ∀ b, ⟪b, j w⟫_ℂ = ∫ h, conj ⟪w, σ h w⟫_ℂ * ⟪b, ρ h a⟫_ℂ ∂ν := by sorry
