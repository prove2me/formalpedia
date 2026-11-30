-- Prove2me | Theorems.hex_bf.hex_82.Thm_GlobalTheory_DivLead_continuousOn_leadM
-- name    : GlobalTheory.DivLead.continuousOn_leadM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:56:52.593236+00:00
-- url     : https://prove2.me/theorems/bf82373e-b82d-566d-a7bc-705614cf2218
-- title:
--   Div Lead: continuous On lead M
-- statement:
--   The Div Lead construction uses the continuous On lead M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ContinuousOnLeadM.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ContinuousOnLeadM.lean#L14-L21

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_ba.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NmatZeroMemBor
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnLeadM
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
open GlobalTheory GlobalTheory.DivLead
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.DivLead.continuousOn_leadM {r n δ : ℕ} (X : Data E r) {U : Set (Frame X.Ψ r)}
    {s : Fin n → Frame X.Ψ r → ℂ} {w : Frame X.Ψ r → ℂ} {t : Fin δ → Frame X.Ψ r → ℂ}
    (hs : ∀ k, ContinuousOn (s k) U) (hw : ContinuousOn w U) (ht : ∀ k, ContinuousOn (t k) U)
    (T a : ℕ) (cc : (Fin n → ℕ) → Fin δ → ℂ) : ContinuousOn (leadM X s w t T a cc) U := by sorry
