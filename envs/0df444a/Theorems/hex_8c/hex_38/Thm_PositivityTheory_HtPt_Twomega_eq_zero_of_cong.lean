-- Prove2me | Theorems.hex_8c.hex_38.Thm_PositivityTheory_HtPt_Twomega_eq_zero_of_cong
-- name    : PositivityTheory.HtPt.Twomega.eq_zero_of_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:51:28.762552+00:00
-- url     : https://prove2.me/theorems/8c38887e-cb00-565f-99bf-fb10aae16b3e
-- title:
--   Twomega: eq zero of cong
-- statement:
--   The Twomega construction uses the eq zero of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L31-L36

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twomega
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
variable {p : ℕ} {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]

theorem PositivityTheory.HtPt.Twomega.eq_zero_of_cong [Module.Free O M] [Module.Finite O M] (hO : IsAdicComplete (Ideal.span {(p : O)}) O)
    (w : M) (h : ∀ n, ∃ u : M, w = 0 + (p ^ n) • u) : w = 0 := by sorry
