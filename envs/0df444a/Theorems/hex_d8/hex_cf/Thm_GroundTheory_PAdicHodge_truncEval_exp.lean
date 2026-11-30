-- Prove2me | Theorems.hex_d8.hex_cf.Thm_GroundTheory_PAdicHodge_truncEval_exp
-- name    : GroundTheory.PAdicHodge.truncEval_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:59.691089+00:00
-- url     : https://prove2.me/theorems/d8cfe33e-6b89-4f73-aab7-3512b505be77
-- title:
--   PAdic Hodge: trunc Eval exp
-- statement:
--   The PAdic Hodge construction uses the trunc Eval exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L67-L72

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

theorem GroundTheory.PAdicHodge.truncEval_exp {n : ℕ} {s : S} (hs : s ^ n = 0) :
    truncEval s hs (exp ℚ) = IsNilpotent.exp s := by sorry
