-- Prove2me | Theorems.hex_93.hex_38.Thm_PositivityTheory_HtPt_Ca_bil_compR
-- name    : PositivityTheory.HtPt.Ca.bil_compR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:22:18.904108+00:00
-- url     : https://prove2.me/theorems/9338df30-a817-420b-8aa5-7eb24f62c77b
-- title:
--   Ca: bil comp R
-- statement:
--   The Ca construction uses the bil comp R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L78-L82

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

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

theorem PositivityTheory.HtPt.Ca.bil_compR {f : PS R 2 d} (hf : AxOne f) {φ : Pt R 1 d} (hφ : Z φ) :
    bil (ev (n := 2) ![pt R d 0, comp1 φ (pt R d 1)] f) 1 1 = bil f 1 1 * lin φ 1 := by sorry
