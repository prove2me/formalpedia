-- Prove2me | Theorems.hex_b4.hex_d5.Thm_DiscreteGroups_sglob_LConv_Comm_arith_local
-- name    : DiscreteGroups.sglob.LConv.Comm.arith_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:42.635795+00:00
-- url     : https://prove2.me/theorems/b4d58c04-5b6d-597e-b64e-74355c4e268a
-- title:
--   Comm: arith local
-- statement:
--   The Comm construction uses the arith local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L404-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvComm.lean#L404-L431

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm

theorem DiscreteGroups.sglob.LConv.Comm.arith_local (t c n m n1 dA dA' d1 : ℕ) (hdim : n1 + m = n) (hI : dA ≤ m * n)
    (hsum2 : dA ≤ dA' + d1) (hA' : t * t * dA' ≤ n ^ 2 + c * n)
    (h1 : 1 ≤ m → t * d1 ≤ n1 ^ 2 + c * n1) : t * dA ≤ n ^ 2 + c * n := by sorry
