-- Prove2me | Theorems.hex_ab.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_rt_ae
-- name    : ReciprocityTheory.ChartRestriction.DS.GraphTrick.rt_ae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:37:08.956266+00:00
-- url     : https://prove2.me/theorems/ab529fc1-a8d2-59b8-88ce-39ee40460f14
-- title:
--   Graph Trick: rt ae
-- statement:
--   The Graph Trick construction uses the rt ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L51-L54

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
variable (ρ : G → (H →L[ℂ] H)) (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)

theorem ReciprocityTheory.ChartRestriction.DS.GraphTrick.rt_ae (h : G) (f : Lp ℂ 2 μ) : (rt hR h f : G → ℂ) =ᵐ[μ] fun g => f (g * h) := by sorry
