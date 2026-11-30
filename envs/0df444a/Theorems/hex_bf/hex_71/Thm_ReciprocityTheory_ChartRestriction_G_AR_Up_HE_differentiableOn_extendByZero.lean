-- Prove2me | Theorems.hex_bf.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_differentiableOn_extendByZero
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.HE.differentiableOn_extendByZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:19:39.661489+00:00
-- url     : https://prove2.me/theorems/bf710edb-96fb-55b1-aff2-be86a84e893f
-- title:
--   HE: differentiable On extend By Zero
-- statement:
--   The HE construction uses the differentiable On extend By Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfC.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfC.lean#L71-L82

import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {n : ℕ} {U : Set (V n)}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.HE.differentiableOn_extendByZero (hU : IsOpen U) {F : U → ℂ} (hF : Holo n (Subtype.val : U → V n) F) :
    DifferentiableOn ℂ (ext0 F) U := by sorry
