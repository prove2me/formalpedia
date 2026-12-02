-- Prove2me | Theorems.hex_d4.hex_bc.Thm_GlobalTheory_CuspCompact_exists_compact_of_le_sum_pnorm_sq
-- name    : GlobalTheory.CuspCompact.exists_compact_of_le_sum_pnorm_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:10:01.883979+00:00
-- url     : https://prove2.me/theorems/d4bcc27b-5270-5d5e-b05a-8dab22762ebc
-- title:
--   Cusp Compact: exists compact of le sum pnorm sq
-- statement:
--   The Cusp Compact construction uses the exists compact of le sum pnorm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsCompactOfLeSumPnormSq.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsCompactOfLeSumPnormSq.lean#L33-L56

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfLeSumPnormSq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
open GlobalTheory.CuspCompact
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CuspCompact.exists_compact_of_le_sum_pnorm_sq :
    LineBundleFirstBoundGlobalGeneration (E := E) → MahlerCompactnessCriterion (E := E) →
    ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X) (c0 : ℝ), 0 < c0 →
    ∃ C : Set (Frame X.Ψ r), IsCompact C ∧ C ⊆ X.dom ∧ ∀ x ∈ X.dom,
      c0 ≤ ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 →
        ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ C := by sorry
