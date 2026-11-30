-- Prove2me | Theorems.hex_6b.hex_6d.Thm_GroundTheory_PAdicHodge_free_iff_isTorsionFree
-- name    : GroundTheory.PAdicHodge.free_iff_isTorsionFree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:05.967534+00:00
-- url     : https://prove2.me/theorems/6b6dd20a-881a-48f6-8b52-74087883e489
-- title:
--   PAdic Hodge: free iff is Torsion Free
-- statement:
--   The PAdic Hodge construction uses the free iff is Torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L122-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L122-L123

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
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem GroundTheory.PAdicHodge.free_iff_isTorsionFree [Module.Finite R M] : Module.Free R M ↔ IsTorsionFree R M := by sorry
