-- Prove2me | Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Giv_oc_tuo
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.oc_tuo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:54:25.489289+00:00
-- url     : https://prove2.me/theorems/c4367df3-c8ba-59ea-87bf-cc0438a0bd7a
-- title:
--   Giv: oc tuo
-- statement:
--   The Giv construction uses the oc tuo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalLeviPshRegularization.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalLeviPshRegularization.lean#L57-L66

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {D : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.oc_tuo {E ι : Type*} [NormedAddCommGroup E] {l : Filter ι} {X : Type*} {K : Set X}
    {F G : ι → X → E} {f g : X → E} (h : TendstoUniformlyOn F f l K)
    (he : ∀ᶠ t in l, ∀ z ∈ K, G t z - g z = F t z - f z) : TendstoUniformlyOn G g l K := by sorry
