-- Prove2me | Theorems.hex_b0.hex_f5.Thm_PositivityTheory_UnitaryDecomposition_schur_haar
-- name    : PositivityTheory.UnitaryDecomposition.schur_haar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:39:23.660574+00:00
-- url     : https://prove2.me/theorems/b0f5999d-b8fa-5688-a8e5-e3285c8df894
-- title:
--   Unitary Decomposition: schur haar
-- statement:
--   The Unitary Decomposition construction uses the schur haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ExistsIntertwiner.lean#L120-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ExistsIntertwiner.lean#L120-L133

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
open Formalism.REAL Formalism.MainNotions.S Formalism.MainNotions.BridgeCSchur
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
  {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem PositivityTheory.UnitaryDecomposition.schur_haar [CompleteSpace H'] {mu : Fin n → ℝ} (hσ : IsDS ε' mu σ) (ν : Measure (UJ ε')) [ν.IsHaarMeasure] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v w v' w' : H', Integrable (fun g : UJ ε' => ⟪w, σ (um g) v⟫_ℂ * conj ⟪w', σ (um g) v'⟫_ℂ) ν ∧
      ∫ g : UJ ε', ⟪w, σ (um g) v⟫_ℂ * conj ⟪w', σ (um g) v'⟫_ℂ ∂ν = κ * (⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ) := by sorry
