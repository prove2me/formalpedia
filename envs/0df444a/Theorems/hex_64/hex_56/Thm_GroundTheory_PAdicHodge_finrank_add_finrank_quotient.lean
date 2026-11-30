-- Prove2me | Theorems.hex_64.hex_56.Thm_GroundTheory_PAdicHodge_finrank_add_finrank_quotient
-- name    : GroundTheory.PAdicHodge.finrank_add_finrank_quotient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:06.514651+00:00
-- url     : https://prove2.me/theorems/64569e88-b969-4703-8018-dc0630ed2120
-- title:
--   PAdic Hodge: finrank add finrank quotient
-- statement:
--   The PAdic Hodge construction uses the finrank add finrank quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L178-L181

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem GroundTheory.PAdicHodge.finrank_add_finrank_quotient [Module.Finite R M] (N : Submodule R M) :
    finrank R N + finrank R (M ⧸ N) = finrank R M := by sorry
