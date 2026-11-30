-- Prove2me | Theorems.hex_67.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_exists_nearA
-- name    : ReciprocityTheory.ChartRestriction.DS.exists_nearA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:57:41.982624+00:00
-- url     : https://prove2.me/theorems/6736f02a-97dd-5ed9-9c8f-d2704c542a79
-- title:
--   DS: exists near A
-- statement:
--   The DS construction uses the exists near A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L353-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L353-L420

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.exists_nearA (hσ : IsURepOn (UJset ε) σ) {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U)
    (h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ U) {m : ℕ} (b : Fin m → H) {η : ℝ} (hη : 0 < η) :
    ∃ α, AdmA ε U α ∧ ∀ i, ‖cvA ε σ α (b i) - b i‖ ≤ η := by sorry
