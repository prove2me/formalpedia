-- Prove2me | Theorems.hex_91.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_re_trace_conj_diag
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.re_trace_conj_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:22.896407+00:00
-- url     : https://prove2.me/theorems/91a16dad-db24-5c84-9401-c5d396748a45
-- title:
--   Lie Exponential Majorant: re trace conj diag
-- statement:
--   The Lie Exponential Majorant construction uses the re trace conj diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/LieExponentialMajorantHolds.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/LieExponentialMajorantHolds.lean#L11-L13

import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds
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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.re_trace_conj_diag {V : Matrix (Fin n) (Fin n) ℂ} (hV1 : star V * V = 1) (d : Fin n → ℝ) :
    (trace (V * diagonal (fun i => (d i : ℂ)) * star V)).re = ∑ i, d i := by sorry
