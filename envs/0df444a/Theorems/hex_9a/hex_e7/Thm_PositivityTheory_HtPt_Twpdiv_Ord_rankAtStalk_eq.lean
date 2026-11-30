-- Prove2me | Theorems.hex_9a.hex_e7.Thm_PositivityTheory_HtPt_Twpdiv_Ord_rankAtStalk_eq
-- name    : PositivityTheory.HtPt.Twpdiv.Ord.rankAtStalk_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:51:32.398138+00:00
-- url     : https://prove2.me/theorems/9ae721be-dfe0-52db-8e16-c076752aa7c7
-- title:
--   Ord: rank At Stalk eq
-- statement:
--   The Ord construction uses the rank At Stalk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivHopf.lean#L218-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivHopf.lean#L218-L222

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
import Theorems.hex_d4.hex_b1.Thm_GlobalTheory_AugCot_rankAtStalk_eq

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

theorem PositivityTheory.HtPt.Twpdiv.Ord.rankAtStalk_eq [IsDomain R] [IsLocalRing R] (q : PrimeSpectrum R) :
    Module.rankAtStalk (Ord h) q = Nat.card T := by sorry
