-- Prove2me | Theorems.hex_97.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_finite_monomials_of_degree_le
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.finite_monomials_of_degree_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:25:00.740351+00:00
-- url     : https://prove2.me/theorems/9791f1d7-ec01-5fe4-ae79-5a864dc68b0d
-- title:
--   TRGap: finite monomials of degree le
-- statement:
--   The TRGap construction uses the finite monomials of degree le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TotalDegreeBindLeOfLinear.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TotalDegreeBindLeOfLinear.lean#L12-L17

import Definitions.hex_1f.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DiracSquareMemLayer
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.finite_monomials_of_degree_le (d : ℕ) : {m : EntIdx n →₀ ℕ | (m.sum fun _ e => e) ≤ d}.Finite := by sorry
