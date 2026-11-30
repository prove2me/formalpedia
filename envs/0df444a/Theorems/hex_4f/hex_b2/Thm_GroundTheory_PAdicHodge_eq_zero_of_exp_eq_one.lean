-- Prove2me | Theorems.hex_4f.hex_b2.Thm_GroundTheory_PAdicHodge_eq_zero_of_exp_eq_one
-- name    : GroundTheory.PAdicHodge.eq_zero_of_exp_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:31.16393+00:00
-- url     : https://prove2.me/theorems/4fb25ace-cf4a-5cbd-9169-a3e6fac72cd5
-- title:
--   PAdic Hodge: eq zero of exp eq one
-- statement:
--   The PAdic Hodge construction uses the eq zero of exp eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L84-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L84-L111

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

theorem GroundTheory.PAdicHodge.eq_zero_of_exp_eq_one {c : S} (hc : IsNilpotent c) (h : IsNilpotent.exp c = 1) : c = 0 := by sorry
