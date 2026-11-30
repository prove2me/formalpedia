-- Prove2me | Theorems.hex_91.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_d_comp1_pt
-- name    : PositivityTheory.HtPt.Ca.cc_d_comp1_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:01:06.998658+00:00
-- url     : https://prove2.me/theorems/911a424f-5781-4222-9016-519534a92554
-- title:
--   Ca: cc d comp1 pt
-- statement:
--   The Ca construction uses the cc d comp1 pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L205-L213

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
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

theorem PositivityTheory.HtPt.Ca.cc_d_comp1_pt {n : ℕ} (φ : Pt R 1 d) (j k : Fin n) (i l : Fin d) :
    constantCoeff (pderiv R (k, l) (comp1 φ (pt R d j) i)) = if j = k then lin φ 1 i l else 0 := by sorry
