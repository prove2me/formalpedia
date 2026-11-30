-- Prove2me | Theorems.hex_c7.hex_a7.Thm_GroundTheory_PAdicHodge_nnnorm_multiset_sum_le_of_forall
-- name    : GroundTheory.PAdicHodge.nnnorm_multiset_sum_le_of_forall
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:51.470387+00:00
-- url     : https://prove2.me/theorems/c7a706a5-1060-4ab1-afb7-d08bb53deb32
-- title:
--   PAdic Hodge: nnnorm multiset sum le of forall
-- statement:
--   The PAdic Hodge construction uses the nnnorm multiset sum le of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRootPoly.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRootPoly.lean#L12-L19

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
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
open Polynomial
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem GroundTheory.PAdicHodge.nnnorm_multiset_sum_le_of_forall {m : Multiset F} {B : NNReal} (h : ∀ x ∈ m, ‖x‖₊ ≤ B) :
    ‖m.sum‖₊ ≤ B := by sorry
