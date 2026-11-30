-- Prove2me | Theorems.hex_7c.hex_4d.Thm_GroundTheory_PAdicHodge_eq_of_exp_eq
-- name    : GroundTheory.PAdicHodge.eq_of_exp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:59.951489+00:00
-- url     : https://prove2.me/theorems/7c4db5c6-916d-4a46-ae27-47eeeab7b739
-- title:
--   PAdic Hodge: eq of exp eq
-- statement:
--   The PAdic Hodge construction uses the eq of exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L113-L121

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open PowerSeries
variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem GroundTheory.PAdicHodge.eq_of_exp_eq {a b : S} (ha : IsNilpotent a) (hb : IsNilpotent b)
    (h : IsNilpotent.exp a = IsNilpotent.exp b) : a = b := by sorry
