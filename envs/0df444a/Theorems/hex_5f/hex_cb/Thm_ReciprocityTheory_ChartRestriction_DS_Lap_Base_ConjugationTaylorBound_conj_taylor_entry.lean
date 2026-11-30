-- Prove2me | Theorems.hex_5f.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_ConjugationTaylorBound_conj_taylor_entry
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.conj_taylor_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:32:02.127087+00:00
-- url     : https://prove2.me/theorems/5fcbbf52-e5b7-54df-84c0-c0ebb40600df
-- title:
--   Conjugation Taylor Bound: conj taylor entry
-- statement:
--   The Conjugation Taylor Bound construction uses the conj taylor entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L161-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L161-L170

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_cc.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NormMatrixTripleProductLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
open scoped NNReal
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.conj_taylor_entry (R : ℝ) (hR : 0 ≤ R) (Y M : Matrix (Fin n) (Fin n) ℂ)
    (hY : ∀ i j, ‖Y i j‖ ≤ R) (hM : ∀ i j, ‖M i j‖ ≤ R) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (i j : Fin n) :
    ‖(NormedSpace.exp ((τ : ℂ) • Y) * M * NormedSpace.exp (-((τ : ℂ) • Y)) - M -
        (τ : ℂ) • (Y * M - M * Y)) i j‖ ≤
      (n * R) * (2 * (n * R) ^ 2 * Real.exp (n * R) + (n * R) ^ 2 +
        2 * (n * R) ^ 3 * Real.exp (n * R) + (n * R) ^ 4 * Real.exp (n * R) ^ 2) * τ ^ 2 := by sorry
