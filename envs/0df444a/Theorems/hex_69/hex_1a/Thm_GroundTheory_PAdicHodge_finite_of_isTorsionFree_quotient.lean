-- Prove2me | Theorems.hex_69.hex_1a.Thm_GroundTheory_PAdicHodge_finite_of_isTorsionFree_quotient
-- name    : GroundTheory.PAdicHodge.finite_of_isTorsionFree_quotient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:08.877589+00:00
-- url     : https://prove2.me/theorems/691a6cdd-12ce-4f92-b0c2-75267165e51d
-- title:
--   PAdic Hodge: finite of is Torsion Free quotient
-- statement:
--   The PAdic Hodge construction uses the finite of is Torsion Free quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L163-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeBezout.lean#L163-L165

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
variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable (N : Submodule R M) [IsTorsionFree R (M ⧸ N)]

theorem GroundTheory.PAdicHodge.finite_of_isTorsionFree_quotient : Module.Finite R N := by sorry
