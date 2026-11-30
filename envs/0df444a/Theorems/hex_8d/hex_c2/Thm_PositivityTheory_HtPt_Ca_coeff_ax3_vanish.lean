-- Prove2me | Theorems.hex_8d.hex_c2.Thm_PositivityTheory_HtPt_Ca_coeff_ax3_vanish
-- name    : PositivityTheory.HtPt.Ca.coeff_ax3_vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:47:22.607967+00:00
-- url     : https://prove2.me/theorems/8dc298bb-a21f-4cf1-8116-2ea854c24974
-- title:
--   Ca: coeff ax3 vanish
-- statement:
--   The Ca construction uses the coeff ax3 vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L13-L29

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
open ReciprocityTheory.ChartRestriction.G.TB.Canon

theorem PositivityTheory.HtPt.Ca.coeff_ax3_vanish {f : PS R 3 d} (hf : Ax3 f) (D : Fin 3 × Fin d →₀ ℕ) (hD : D ≠ 0) (k : Fin 3)
    (hk : ∀ b, D (k, b) = 0) : coeff D f = 0 := by sorry
