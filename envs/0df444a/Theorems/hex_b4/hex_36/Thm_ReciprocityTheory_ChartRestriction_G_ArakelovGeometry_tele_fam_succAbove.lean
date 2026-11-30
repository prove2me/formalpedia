-- Prove2me | Theorems.hex_b4.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_fam_succAbove
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.tele_fam_succAbove
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:54:42.452114+00:00
-- url     : https://prove2.me/theorems/b436467d-3340-49d9-94f6-9d6f698edf69
-- title:
--   Arakelov Geometry: tele fam succ Above
-- statement:
--   The Arakelov Geometry construction uses the tele fam succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ATeleSt.lean#L146-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ATeleSt.lean#L146-L155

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

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.tele_fam_succAbove (m₀ m₁ : ConeMetric ℂ (Ix κ)) (D i : ℕ) (hi : i < D + 1) (k : ℕ)
    (hk : k = i ∨ k = i + 1) :
    tele_fam m₀ m₁ (D + 1) k ∘ (⟨i, hi⟩ : Fin (D + 1)).succAbove = tele_fam m₀ m₁ D i := by sorry
