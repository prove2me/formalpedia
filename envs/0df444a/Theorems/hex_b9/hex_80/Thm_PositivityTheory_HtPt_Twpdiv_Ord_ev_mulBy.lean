-- Prove2me | Theorems.hex_b9.hex_80.Thm_PositivityTheory_HtPt_Twpdiv_Ord_ev_mulBy
-- name    : PositivityTheory.HtPt.Twpdiv.Ord.ev_mulBy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:36.056304+00:00
-- url     : https://prove2.me/theorems/b980a1b5-7d43-5a10-b3c9-be693efe3b8b
-- title:
--   Ord: ev mul By
-- statement:
--   The Ord construction uses the ev mul By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivHopf.lean#L170-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivHopf.lean#L170-L173

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.PDiv Coalgebra Bialgebra WithConv
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] {A : Subalgebra R (T → R)}
open PositivityTheory.HtPt.Twpdiv.Ord
variable (h : IsHopfOrder A)
variable [Finite T]

theorem PositivityTheory.HtPt.Twpdiv.Ord.ev_mulBy (t : T) (k : ℕ) (f : Ord h) : ev h t (mulBy R (Ord h) k f) = ev h (t ^ k) f := by sorry
