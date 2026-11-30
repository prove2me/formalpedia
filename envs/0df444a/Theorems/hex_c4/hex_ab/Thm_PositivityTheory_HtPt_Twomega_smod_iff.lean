-- Prove2me | Theorems.hex_c4.hex_ab.Thm_PositivityTheory_HtPt_Twomega_smod_iff
-- name    : PositivityTheory.HtPt.Twomega.smod_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:27.816061+00:00
-- url     : https://prove2.me/theorems/c4abf253-e6cd-523d-ae68-9f70c33ee730
-- title:
--   Twomega: smod iff
-- statement:
--   The Twomega construction uses the smod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twomega.lean#L26-L29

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

theorem PositivityTheory.HtPt.Twomega.smod_iff (n : ℕ) (a b : O) :
    a ≡ b [SMOD (Ideal.span {(p : O)} ^ n • ⊤ : Submodule O O)] ↔ (p : O) ^ n ∣ b - a := by sorry
