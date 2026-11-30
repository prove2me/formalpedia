-- Prove2me | Theorems.hex_88.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_graph_isClosed
-- name    : ReciprocityTheory.ChartRestriction.DS.GraphTrick.graph_isClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:40.969974+00:00
-- url     : https://prove2.me/theorems/88aa9c1f-b5e5-5b97-833d-51595cb0122d
-- title:
--   Graph Trick: graph is Closed
-- statement:
--   The Graph Trick construction uses the graph is Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L29-L43

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ReciprocityTheory.ChartRestriction.DS.GraphTrick.graph_isClosed (ρ : G → (H →L[ℂ] H)) (w₀ : H) : IsClosed (graph μ ρ w₀ : Set (WithLp 2 (H × Lp ℂ 2 μ))) := by sorry
