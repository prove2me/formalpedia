-- Prove2me | Theorems.hex_4a.hex_e2.Thm_PositivityTheory_HtPt_Cb_ev_pow_two_eq
-- name    : PositivityTheory.HtPt.Cb.ev_pow_two_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:35:50.834379+00:00
-- url     : https://prove2.me/theorems/4ae29f0d-64a8-55c0-ba99-5bd105a8fdda
-- title:
--   Cb: ev pow two eq
-- statement:
--   The Cb construction uses the ev pow two eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L91-L93

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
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
variable {R : Type} [CommRing R] {d : ℕ} (p : ℕ)

theorem PositivityTheory.HtPt.Cb.ev_pow_two_eq (g : PS R 2 d) : ev (n := 2) ![ptPow R d p 0, pt R d 1] g =
    subst (fun s : Fin 2 × Fin d => (X s : PS R 2 d) ^ (if s.1 = 0 then p else 1)) g := by sorry
