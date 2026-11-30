-- Prove2me | Theorems.hex_b5.hex_2b.Thm_PositivityTheory_HtPt_Cb_coeff_ev_pow_one
-- name    : PositivityTheory.HtPt.Cb.coeff_ev_pow_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:36:35.863289+00:00
-- url     : https://prove2.me/theorems/b52be08b-9915-4c9a-bb61-5cdb1b4b8b89
-- title:
--   Cb: coeff ev pow one
-- statement:
--   The Cb construction uses the coeff ev pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L104-L112

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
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
variable {R : Type} [CommRing R] {d : ℕ} (p : ℕ)
variable [hp : Fact p.Prime]

theorem PositivityTheory.HtPt.Cb.coeff_ev_pow_one (g : PS R 1 d) (j : Fin d) :
    coeff (Finsupp.single ((0 : Fin 1), j) p) (ev (n := 1) ![ptPow R d p 0] g) =
      coeff (Finsupp.single ((0 : Fin 1), j) 1) g := by sorry
