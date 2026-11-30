-- Prove2me | Theorems.hex_98.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nabVal_additive
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.nabVal_additive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:07:55.764075+00:00
-- url     : https://prove2.me/theorems/98502f1b-87f1-5872-a551-bbc5e3cc9b44
-- title:
--   Pullback Sections: nab Val additive
-- statement:
--   The Pullback Sections construction uses the nab Val additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/TaylorPSEqTay.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/TaylorPSEqTay.lean#L29-L40

import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_c1.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TaylorPSEqTay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped ContDiff

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.nabVal_additive {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB ℂ d O)
    (hF : ∀ i, B.G.F i = addF ℂ d i) (w0 : O) (m : ℕ) {θ : (Fin d → ℂ) → ℂ} (hθ : ContDiffAt ℂ ω θ 0)
    {ι : Type} [Fintype ι] (u : ι → Fin d → ℂ) (P : MvPolynomial ι ℂ) :
    B.nabVal ℂ 0 w0 m (tay θ 0) u P = ReciprocityTheory.ChartRestriction.G.I2.polyDeriv P u θ 0 := by sorry
