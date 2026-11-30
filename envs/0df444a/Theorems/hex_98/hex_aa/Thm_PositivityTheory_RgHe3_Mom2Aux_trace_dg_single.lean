-- Prove2me | Theorems.hex_98.hex_aa.Thm_PositivityTheory_RgHe3_Mom2Aux_trace_dg_single
-- name    : PositivityTheory.RgHe3.Mom2Aux.trace_dg_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:21.665138+00:00
-- url     : https://prove2.me/theorems/98aaf8c6-a469-5bd7-978b-ab88ae078424
-- title:
--   Mom2 Aux: trace dg single
-- statement:
--   The Mom2 Aux construction uses the trace dg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L28-L38

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_8b.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_TraceSingleMoments_SecondMomentOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.Mom2Aux

theorem PositivityTheory.RgHe3.Mom2Aux.trace_dg_single {m : ℕ} (d : Fin m → ℝ) (a b : Fin m) :
    trace (dg d * Matrix.single a b (1 : ℂ)) = if a = b then ((d a : ℝ) : ℂ) else 0 := by sorry
