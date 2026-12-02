-- Prove2me | Theorems.hex_d5.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_hfun_diff
-- name    : ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.hfun_diff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:11.961795+00:00
-- url     : https://prove2.me/theorems/d52ff227-aa04-5406-ac59-0e1afe6772f3
-- title:
--   Fractional Slice Domains: hfun diff
-- statement:
--   The Fractional Slice Domains construction uses the hfun diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FractionalSliceDomains.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FundamentalDomains/FractionalSliceDomains.lean#L84-L92

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
variable {r : ℕ} (X : Data E r)
variable {ξ : Fin r → E} {x : Frame X.Ψ r} {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))

theorem ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.hfun_diff (P : Frame X.Ψ r → ℂ) (la : Wt X.Ψ r) (hP : X.IsSec la P) (hx : x ∈ X.dom)
    (hξ : X.IsIso ξ) :
    DifferentiableOn ℂ (hfun X P ξ x ω) (ReciprocityTheory.L2DbarEstimates.Y.tube n (Om X ξ x ω)) := by sorry
