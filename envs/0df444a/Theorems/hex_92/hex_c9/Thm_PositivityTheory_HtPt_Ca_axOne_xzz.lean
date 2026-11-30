-- Prove2me | Theorems.hex_92.hex_c9.Thm_PositivityTheory_HtPt_Ca_axOne_xzz
-- name    : PositivityTheory.HtPt.Ca.axOne_xzz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:31:59.224553+00:00
-- url     : https://prove2.me/theorems/92c9b118-43b1-5504-ae3f-1d0811bef00f
-- title:
--   Ca: ax One xzz
-- statement:
--   The Ca construction uses the ax One xzz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Comp1IdentityLeft.lean#L318-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Comp1IdentityLeft.lean#L318-L331

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_c6.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_left
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_right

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
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (eXv eZ swE coeff_ev_zero_left coeff_ev_zero_right coeff_ev_swap')
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]

theorem PositivityTheory.HtPt.Ca.axOne_xzz {f : PS R 3 d} (hf : Ax3 f) {φ ψ : Pt R 1 d} (hφ : Z φ) (hψ : Z ψ) :
    AxOne (ev (n := 2) ![pt R d 0, comp1 φ (pt R d 1), comp1 ψ (pt R d 1)] f) := by sorry
