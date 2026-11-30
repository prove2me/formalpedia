-- Prove2me | Theorems.hex_71.hex_80.Thm_PositivityTheory_HtPt_Cb_germCompOne_identityPoint_left
-- name    : PositivityTheory.HtPt.Cb.germCompOne_identityPoint_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:37:50.236708+00:00
-- url     : https://prove2.me/theorems/7180bf89-db02-477c-8e2d-379ea26c3308
-- title:
--   Cb: germ Comp One identity Point left
-- statement:
--   The Cb construction uses the germ Comp One identity Point left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L90-L91

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}

theorem PositivityTheory.HtPt.Cb.germCompOne_identityPoint_left (φ : Pt R 1 d) : comp1 φ (pt R (n := 1) d 0) = φ := by sorry
