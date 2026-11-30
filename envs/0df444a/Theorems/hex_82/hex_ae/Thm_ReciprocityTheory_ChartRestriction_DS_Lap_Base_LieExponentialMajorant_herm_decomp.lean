-- Prove2me | Theorems.hex_82.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_herm_decomp
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.herm_decomp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:33:05.293306+00:00
-- url     : https://prove2.me/theorems/82aef7cd-8951-59a3-87c7-e74758ade3be
-- title:
--   Lie Exponential Majorant: herm decomp
-- statement:
--   The Lie Exponential Majorant construction uses the herm decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqZeroOfInPOfNoncompactRankZero.lean#L148-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqZeroOfInPOfNoncompactRankZero.lean#L148-L167

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.herm_decomp {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℝ), star V * V = 1 ∧ V * star V = 1 ∧
      X = V * diagonal (fun i => (l i : ℂ)) * star V ∧
      NormedSpace.exp X = V * diagonal (fun i => (Real.exp (l i) : ℂ)) * star V := by sorry
