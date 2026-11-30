-- Prove2me | Theorems.hex_86.hex_b4.Thm_PositivityTheory_HtPt_Ca_germ_ev_ev_single_point_comp
-- name    : PositivityTheory.HtPt.Ca.germ_ev_ev_single_point_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:46:22.558624+00:00
-- url     : https://prove2.me/theorems/86b4257f-a59f-537f-bb36-012dd1be3b4e
-- title:
--   Ca: germ ev ev single point comp
-- statement:
--   The Ca construction uses the germ ev ev single point comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GermCompOneAssocOfConstantCoeffZero.lean#L77-L79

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

theorem PositivityTheory.HtPt.Ca.germ_ev_ev_single_point_comp {m n : ℕ} {a : Pt R m d} {b : Fin m → Pt R n d} (ha : Z a) (hb : ZZ b) (f : PS R 1 d) :
    ev b (ev ![a] f) = ev ![evP b a] f := by sorry
