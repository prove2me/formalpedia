-- Prove2me | Theorems.hex_bf.hex_ca.Thm_PositivityTheory_HtPt_Twpdiv_Ord_finrank_eq
-- name    : PositivityTheory.HtPt.Twpdiv.Ord.finrank_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:28:48.894019+00:00
-- url     : https://prove2.me/theorems/bfca3207-78a9-536e-9fac-712ddf494641
-- title:
--   Ord: finrank eq
-- statement:
--   The Ord construction uses the finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivHopf.lean#L204-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivHopf.lean#L204-L216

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

theorem PositivityTheory.HtPt.Twpdiv.Ord.finrank_eq [IsDomain R] : Module.finrank R (Ord h) = Nat.card T := by sorry
