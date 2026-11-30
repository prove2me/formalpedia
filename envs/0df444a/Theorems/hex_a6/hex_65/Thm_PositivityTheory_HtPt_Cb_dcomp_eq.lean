-- Prove2me | Theorems.hex_a6.hex_65.Thm_PositivityTheory_HtPt_Cb_dcomp_eq
-- name    : PositivityTheory.HtPt.Cb.dcomp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:24:02.309173+00:00
-- url     : https://prove2.me/theorems/a665d318-b206-5355-a0f4-f18f5f64e3c6
-- title:
--   Cb: dcomp eq
-- statement:
--   The Cb construction uses the dcomp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L36-L40

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d m n : ℕ}

theorem PositivityTheory.HtPt.Cb.dcomp_eq (s : Fin n) (φ : Pt R 1 d) (j c : Fin d) :
    pderiv R (s, j) (comp1 φ (pt R d s) c) = ev ![pt R d s] (pderiv R ((0 : Fin 1), j) (φ c)) := by sorry
