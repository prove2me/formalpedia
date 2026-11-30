-- Prove2me | Theorems.hex_d6.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_ofCone_tensor
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.tele_ofCone_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:55:07.338809+00:00
-- url     : https://prove2.me/theorems/d67cd397-1b8d-4f12-bcfb-2304ee31df2f
-- title:
--   Arakelov Geometry: tele of Cone tensor
-- statement:
--   The Arakelov Geometry construction uses the tele of Cone tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ATeleSt.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ATeleSt.lean#L104-L115

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.tele_ofCone_tensor (m₀ m₁ : ConeMetric ℂ (Ix κ)) :
    HermLine.ofCone m₁ = (HermLine.ofCone m₀).tensor (ratioLine m₀ m₁) := by sorry
