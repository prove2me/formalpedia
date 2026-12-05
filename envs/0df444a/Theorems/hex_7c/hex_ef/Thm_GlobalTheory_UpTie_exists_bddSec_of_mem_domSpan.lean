-- Prove2me | Theorems.hex_7c.hex_ef.Thm_GlobalTheory_UpTie_exists_bddSec_of_mem_domSpan
-- name    : GlobalTheory.UpTie.exists_bddSec_of_mem_domSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:23.461483+00:00
-- url     : https://prove2.me/theorems/7cef592a-b670-52e8-b6da-d4e85e7b09ac
-- title:
--   Up Tie: exists bdd Sec of mem dom Span
-- statement:
--   The Up Tie construction uses the exists bdd Sec of mem dom Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/FinrankDomainSpanLeBinomial.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/FinrankDomainSpanLeBinomial.lean#L13-L21

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
import Definitions.hex_81.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie

theorem GlobalTheory.UpTie.exists_bddSec_of_mem_domSpan {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (la : Wt X.Ψ r) {g : Frame X.Ψ r → ℂ} (hg : g ∈ domSpan X (X.SS la)) :
    ∃ f, X.IsBddSec la f ∧ g = X.dom.indicator f := by sorry
